import TcpLayer.Lemmas.RowsInvPlus
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.RowsInvPlus.Syn.Emit
import TcpLayer.Lemmas.RowsInvPlus.Syn.Rto
import TcpLayer.Lemmas.Row.Path.Native
import TcpLayer.Lemmas.Timers.Deferred
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Progress.Wrap
import TcpLayer.Lemmas.Timers.ColdReset
import TcpLayer.Lemmas.Timers.Row.Deferred
import TcpLayer.Lemmas.Timers.OfferRow
import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Lemmas.Timers.IdleRestart
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Step.Timers.PrepareCompose
import TcpLayer.Lemmas.Timers.Finished
import TcpLayer.Top.Phases
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.MinimalDefs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock
import TcpLayer.Lemmas.ClockFrame
/-! # TcpLayerTopRowsInvPlusPrepare: Layer.deferred on a prepared row: the deferred row with reads -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section RowDeferredPlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem deferRow_cold_bit_local (m : U8) :
    ((m ||| conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  have hdef : conn.COLD_DEFERRED.val = 4 := by unfold conn.COLD_DEFERRED; decide
  rw [UScalar.val_or, hdef]
  intro h0
  have hb : ((m.val ||| 4) &&& 4).testBit 2 = (0 : Nat).testBit 2 := congrArg (·.testBit 2) h0
  rw [Nat.testBit_and, Nat.testBit_or, show (4 : Nat).testBit 2 = true from rfl,
    Bool.or_true, Bool.true_and] at hb
  cases hb

private theorem deferRow_cold_mask_sound_local {c : conn.Conn Bf Rn}
    (h : ColdMaskSound c) : ColdMaskSound (deferRow c) := by
  have hor_tx : ((c.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_TX) =
      (c.cold_mask &&& conn.COLD_TX) := by
    apply UScalar.eq_of_val_eq
    have h1 : (conn.COLD_DEFERRED.bv &&& conn.COLD_TX.bv) = 0#8 := by
      unfold conn.COLD_DEFERRED conn.COLD_TX; decide
    have hbv : ((c.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_TX).bv =
        (c.cold_mask &&& conn.COLD_TX).bv := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hi1 := congrArg (fun x : BitVec 8 => x[i]) h1
      simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or,
        BitVec.getElem_zero] at hi1 ⊢
      cases hm : c.cold_mask.bv[i] <;> cases hd : conn.COLD_DEFERRED.bv[i] <;>
        cases ht : conn.COLD_TX.bv[i] <;> simp [hm, hd, ht] at hi1 ⊢
    exact congrArg BitVec.toNat hbv
  have hor_rx : ((c.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_RX) =
      (c.cold_mask &&& conn.COLD_RX) := by
    apply UScalar.eq_of_val_eq
    have h1 : (conn.COLD_DEFERRED.bv &&& conn.COLD_RX.bv) = 0#8 := by
      unfold conn.COLD_DEFERRED conn.COLD_RX; decide
    have hbv : ((c.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_RX).bv =
        (c.cold_mask &&& conn.COLD_RX).bv := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hi1 := congrArg (fun x : BitVec 8 => x[i]) h1
      simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or,
        BitVec.getElem_zero] at hi1 ⊢
      cases hm : c.cold_mask.bv[i] <;> cases hd : conn.COLD_DEFERRED.bv[i] <;>
        cases hr : conn.COLD_RX.bv[i] <;> simp [hm, hd, hr] at hi1 ⊢
    exact congrArg BitVec.toNat hbv
  refine ⟨fun htx => ?_, fun hrx => ?_⟩
  · change ((c.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
    rw [← UScalar.val_and, hor_tx, UScalar.val_and]; exact h.1 htx
  · change ((c.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
    rw [← UScalar.val_and, hor_rx, UScalar.val_and]; exact h.2 hrx

private theorem or_deferred_rows_ne_zero_local (m : U8) : (m ||| DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  have hbv0 : (m ||| DEFERRED_ROWS).bv = 0#8 := by rw [h0]; rfl
  have hi := congrArg (fun x : BitVec 8 => x[0]) hbv0
  have hd : DEFERRED_ROWS.bv[0] = true := by unfold DEFERRED_ROWS; decide
  simp [UScalar.bv_or, hd] at hi

private theorem or_deferred_rows_and_rows_ne_zero_local (m : U8) :
    ((m ||| DEFERRED_ROWS) &&& DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  have hv : ((m ||| DEFERRED_ROWS) &&& DEFERRED_ROWS).val = 0 := congrArg UScalar.val h0
  rw [UScalar.val_and, UScalar.val_or] at hv
  have hr : DEFERRED_ROWS.val = 1 := by unfold DEFERRED_ROWS; decide
  rw [hr] at hv
  have hb : ((m.val ||| 1) &&& 1).testBit 0 = (0 : Nat).testBit 0 := congrArg (·.testBit 0) hv
  simp [Nat.testBit_and, Nat.testBit_or] at hb

private theorem or_deferred_rows_and_owed_eq_local (m : U8) :
    ((m ||| DEFERRED_ROWS) &&& DEFERRED_OWED) = (m &&& DEFERRED_OWED) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, UScalar.val_or, UScalar.val_and]
  have hr : DEFERRED_ROWS.val = 1 := by unfold DEFERRED_ROWS; decide
  have ho : DEFERRED_OWED.val = 2 := by unfold DEFERRED_OWED; decide
  rw [hr, ho]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases k with
  | zero => simp
  | succ k' =>
    have : (1 : Nat).testBit (k' + 1) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this]

private theorem deferred_mask_bits_or_rows_local (m : U8)
    (h : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8) :
    ((m ||| DEFERRED_ROWS) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have hm : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by rw [h]; rfl
  have hbv : ((m ||| DEFERRED_ROWS) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hmi := congrArg (fun x : BitVec 8 => x[i]) hm
    simp only [UScalar.bv_and, UScalar.bv_not, UScalar.bv_or,
      BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_zero] at hmi ⊢
    cases hm1 : m.bv[i] <;> cases hr1 : DEFERRED_ROWS.bv[i] <;>
      cases ho1 : DEFERRED_OWED.bv[i] <;> simp [hm1, hr1, ho1] at hmi ⊢
  exact congrArg BitVec.toNat hbv

private theorem rowMatches_first_arm_local
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (old : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (empty : row.send.una = row.send.max)
    (notTw : row.state ≠ .TimeWait) (now probe deadline wake : U64)
    (kept : row.ecn.timer_hold = true → deadline.val = seq.FAR.val) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm { row with incarnation := { row.incarnation with
      retrans := { row.incarnation.retrans with
        retry_since := now
        probe_since := probe
        r1_advised := false
        retransmissions := 0#u8
        first_handoff := .Deferred }
      timers := { row.incarnation.timers with retransmit := deadline, wake := wake } } } inc := by
  have noFlight : ¬ row.send.una.val < row.send.max.val := by rw [empty]; exact Nat.lt_irrefl _
  refine { old with
    ecn_sync := ?_
    retrans_sync := fun _ flight => (noFlight flight).elim
    retrans_timer_ge_lastSend := fun _ _ flight => (noFlight flight).elim
    tw_retransmit_clear := fun tw => (notTw tw).elim }
  intro tuple
  obtain ⟨ever, mark, req, echo, cwr, cwrBack, reduced, delayed, redOff, redLe⟩ := old.ecn_sync tuple
  refine ⟨ever, mark, req, echo, cwr, cwrBack, reduced, ?_, redOff, redLe⟩
  intro live
  dsimp only
  intro i x m read process ece eligible window c current below noTimer
  have held := (delayed live i x m read process ece eligible window c current below noTimer).1
  refine ⟨held, ?_⟩
  rw [kept held]
  exact min_le_right _ _

private theorem rmi_deferRow_local
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (old : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm (deferRow c) inc :=
  TcpLayerTopFrame.rowMatchesInc_row_frame
    (fun f p _ => by cases p <;> simp [TcpLayerTopFrame.Part.Same, deferRow, TcpLayerUser.connSynTimestampOffer])
    old

/-- Witness-explicit `deferred_row_rel` preserving the caller's exact `cs` witness on
`l ++ [.deferred (effNow s now).val (slotRecordId at_ row)]`. -/
theorem deferred_row_with_reads {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (hp : s.prepared = Prepared.Row at_)
    (hslot : SlotSome mem s at_ row)
    (hlive : row.state ≠ .Closed)
    (preparedClock : (effNow s now).val ≤ row.now.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now)
    (hdtw : TcpLayerTopInv.DeferredTwLive (effNow s now) row) :
    let ev : CallsEv Msg := .deferred (effNow s now).val (slotRecordId at_ row)
    ∃ s'' armed,
      (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan (effNow s now) = ok armed ∧
      SlotSome mem s'' at_ (deferRow armed) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      s''.clock = effNow s now ∧
      TcpTopRel mem laws config key s'' (l ++ [ev]) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ [ev])) cs ∧
      RowsInv mem laws config key s'' cs (l ++ [ev]) ∧
      NotBeforeInv mem laws s'' cs (l ++ [ev]) ∧
      DueInv mem laws s'' cs (l ++ [ev]) ∧
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [ev] ∧
      OnTime (tcpHostForm config.receive_bytes key) l [ev]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  dsimp only
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  obtain ⟨n, hn, _⟩ := hRows.count_ok
  obtain ⟨n_at, hcnt_at, hlt_at, hrow_at⟩ := hslot
  rw [hn] at hcnt_at
  obtain rfl := ok_inj hcnt_at
  have hat_lt : at_.val < n.val := hlt_at
  obtain ⟨armed, arm, armFields⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row s.built.plan (effNow s now)
  obtain ⟨t', turn', hdef_eq, hcnt', hturn_lt, hread'⟩ :=
    TcpLayerTopTimersChosen.deferred_chosen_row mem laws.rows s now at_ row armed n hp hn hat_lt hrow_at arm
  have armListen (listen : row.state = .Listen) : armed = row := by
    have returned := arm
    rw [TcpLayerTopTimersChosen.arm_deferred_first_spec] at returned
    simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, listen, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at returned
    exact (ok_inj returned).symm
  have armTw (tw : row.state = .TimeWait) : armed = row := by
    have returned := arm
    rw [TcpLayerTopTimersChosen.arm_deferred_first_spec] at returned
    simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, tw, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] at returned
    exact (ok_inj returned).symm
  let marked := deferRow armed
  have frame : marked = { (deferRow row) with
      incarnation.retrans := armed.incarnation.retrans, incarnation.timers := armed.incarnation.timers } := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have advice : armed.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have synR2 : armed.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have persist : armed.incarnation.timers.persist = row.incarnation.timers.persist := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have timeWait : armed.incarnation.timers.time_wait = row.incarnation.timers.time_wait := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have idle : armed.incarnation.timers.idle = row.incarnation.timers.idle := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have ack : armed.incarnation.timers.ack = row.incarnation.timers.ack := by
    rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
  have markedMatch {inc : Inc Msg} (log : List (CallsEv Msg)) (nm : Nat)
      (old : RowMatchesInc (bufLaw laws) (runsLaw laws) log nm row inc) :
      RowMatchesInc (bufLaw laws) (runsLaw laws) log nm marked inc := by
    have matched : RowMatchesInc (bufLaw laws) (runsLaw laws) log nm armed inc := by
      rcases armFields with rfl | ⟨empty, stopped, deadline, wake, rfl, clock, _⟩
      · exact old
      · by_cases tw : row.state = .TimeWait
        · rw [armTw tw]; exact old
        · apply rowMatches_first_arm_local old empty tw _ _ deadline wake
          intro held
          simpa only [held, ↓reduceIte, stopped] using clock
    exact rmi_deferRow_local matched
  let s1 := stepped s now
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s1 with
      rows := t', turn := turn', prepared := Prepared.Nothing,
      deferred_mask := s.deferred_mask ||| DEFERRED_ROWS,
      deferred_at := effNow s now }
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := .deferred (effNow s now).val nm
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev]
  have hnd : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopTimersReset.nonDecreasing_append_singleton hci.non_decreasing
      (fun e he ta hta => le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta) hclk_le) rfl
  obtain ⟨ost, host, host_rest⟩ := hq.owed_match
  have host' : owedState (l ++ [ev]) = some ost := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
  obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
  have hprs' : pendingReports (l ++ [ev]) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have hKept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ [ev]) h :=
    TcpLayerTopTimersReset.kept_append_same_host_silent hRel.kept (by simp [toHostLog, ev]) rfl rfl rfl rfl
      ⟨ost, host'⟩ ⟨prs, hprs'⟩ hnd
  have hslot_iff : ∀ j r', SlotSome mem s'' j r' ↔
      (j = at_ ∧ r' = marked) ∨ (j ≠ at_ ∧ SlotSome mem s j r') := by
    intro j r'
    unfold SlotSome
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n' at hn'
      rw [hcnt'] at hn'; obtain rfl := ok_inj hn'
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = ok (some r') at hr'
      rw [hread' j] at hr'
      by_cases hj : j = at_
      · subst hj; simp only [↓reduceIte] at hr'
        exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr')).symm⟩
      · simp only [hj, ↓reduceIte] at hr'
        exact Or.inr ⟨hj, n, hn, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n', hn', hjlt, hr'⟩)
      · refine ⟨n, hcnt', hat_lt, ?_⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = ok (some marked)
        rw [hread' j]; simp [marked]
      · rw [hn] at hn'; obtain rfl := ok_inj hn'
        refine ⟨n, hcnt', hjlt, ?_⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = ok (some r')
        rw [hread' j]; simp [hne, hr']
  have hslot_back : ∀ j r', SlotSome mem s'' j r' →
      ∃ r0, SlotSome mem s j r0 ∧ (r0 = r' ∨ (j = at_ ∧ r0 = row ∧ r' = marked)) := by
    intro j r' hs
    rcases (hslot_iff j r').1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · exact ⟨row, ⟨n, hn, hat_lt, hrow_at⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨r', hs0, Or.inl rfl⟩
  have lookupFields {j : Usize} {original current : conn.Conn Bf Rn}
      (relation : original = current ∨ (j = at_ ∧ original = row ∧ current = marked)) :
      current.state = original.state ∧ current.ends = original.ends ∧ current.bound = original.bound := by
    rcases relation with same | ⟨_, source, target⟩
    · subst current; exact ⟨rfl, rfl, rfl⟩
    · subst original current; rw [frame]; exact ⟨rfl, rfl, rfl⟩
  have selectedAt (j : Usize) (r0 : conn.Conn Bf Rn)
      (slot : SlotSome mem s j r0) (selected : j = at_) : r0 = row := by
    subst j; obtain ⟨_, _, _, read⟩ := slot
    exact Option.some.inj (ok_inj (read.symm.trans hrow_at))
  have hslot_fwd : ∀ j r0, SlotSome mem s j r0 →
      SlotSome mem s'' j (if j = at_ then marked else r0) := by
    intro j r0 hs0
    by_cases hj : j = at_
    · subst hj; obtain ⟨_, _, _, hr0⟩ := hs0
      have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
      subst hreq; simp only [↓reduceIte]; exact (hslot_iff j marked).2 (Or.inl ⟨rfl, rfl⟩)
    · simp only [hj, ↓reduceIte]; exact (hslot_iff j r0).2 (Or.inr ⟨hj, hs0⟩)
  have hClk' : ClockInv mem laws config.receive_bytes key s'' (l ++ [ev]) := by
    refine hci.frame [.key, .log, .clock, .clockLe, .owed, .owedLen, .owedStart, .turn, .count, .rows, .deferredMask, .deferredAt] ?_ ?_
    · clock_same
    · clock_rest
      case clock_lt_far => change s1.clock.val < seq.FAR.val; rw [hs1_clk]; exact TcpLayerStepClock.effNow_lt_far s now hci.clock_lt_far
      case key_eq => change s1.key = key; unfold s1 stepped; split <;> exact hci.key_eq
      case non_decreasing => exact hnd
      case clock_eq =>
        change s1.clock.val = (tcpHostForm config.receive_bytes key).latest (l ++ [ev])
        rw [hs1_clk, TcpLayerTopTimersReset.latest_append,
          TcpLayerTopTimersReset.latest_singleton _ _ (effNow s now).val rfl, ← hci.clock_eq]
        omega
      case host_time_le =>
        intro e he ta hta
        rw [hsame] at he; change ta ≤ s1.clock.val; rw [hs1_clk]
        exact le_trans (hci.host_time_le e he ta hta) hclk_le
      case owed_cap_pos => change 0 < ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_cap_pos
      case owed_cap_ok => change ((owedLaw laws).view s1.owed).length ≤ _; unfold s1 stepped; split <;> exact hci.owed_cap_ok
      case owed_len_le => change s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_len_le
      case owed_start_lt => change s1.owed_start.val < ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_start_lt
      case turn_bound =>
        intro n' hn' _
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n' at hn'
        rw [hcnt'] at hn'; obtain rfl := ok_inj hn'; exact hturn_lt
      case deferred_clock => intro _; change (effNow s now).val ≤ s1.clock.val; rw [hs1_clk]
      case row_now_le =>
        intro j r' hs
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs
        change r'.now.val ≤ s1.clock.val; rw [hs1_clk]
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using le_trans (hci.row_now_le j r0 hs0) hclk_le
      case row_ecn_hold_clock =>
        intro j r' hs
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs
        change EcnHoldClock r' s1.clock
        rw [hs1_clk]
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hci.row_ecn_hold_clock j r0 hs0).clock_mono hclk_le
        · have prior := hci.row_ecn_hold_clock j r0 hs0
          rcases armFields with same | ⟨_, _, deadline, _, shape, deadlineValue, _⟩
          · unfold marked
            rw [same]
            exact prior.of_frame rfl id rfl hclk_le
          · unfold marked
            rw [shape]
            intro four live held far
            change r0.ecn.timer_hold = true at held
            change deadline = seq.FAR at far
            have sameTimer : deadline = r0.timers.retransmit := by
              apply UScalar.eq_of_val_eq
              simpa only [held, ↓reduceIte] using deadlineValue
            exact (prior four live held (sameTimer.symm.trans far)).trans hclk_le
      case row_fresh_isn =>
        intro j r' hs
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs
        change FreshIsnClock _ r' s1.clock
        rw [hs1_clk]
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hci.row_fresh_isn j r0 hs0).clock_mono hclk_le
        · rw [frame]
          exact (hci.row_fresh_isn j r0 hs0).of_frame id rfl rfl rfl rfl rfl hclk_le
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hQ' : HostQueueInv mem laws s'' (l ++ [ev]) :=
    { owed_match := by
        obtain ⟨h1, h2, h3, h4, h5⟩ := host_rest
        refine ⟨ost, host', by change ost.replies.length = s1.owed_len.val; rw [hs1_ol]; exact h1,
          fun k hk => by
            change k < s1.owed_len.val at hk; rw [hs1_ol] at hk
            change ∃ item entry, ((owedLaw laws).view s1.owed).val[(s1.owed_start.val + k) % ((owedLaw laws).view s1.owed).length]? = _ ∧ _
            rw [hs1_ow, hs1_os]; exact h2 k hk,
          h3,
          fun nm' entry hmem => by
            obtain ⟨j, r0, ends, sq, tos, hop, ts_p, ts_v, ts_e, hs0, hid, hrs, hm⟩ := h4 nm' entry hmem
            refine ⟨j, if j = at_ then marked else r0, ends, sq, tos, hop, ts_p, ts_v, ts_e,
              hslot_fwd j r0 hs0, ?_, ?_, hm⟩
            · split
              · rename_i hit; cases selectedAt j r0 hs0 hit
                simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid
              · exact hid
            · split
              · rename_i hit; cases selectedAt j r0 hs0 hit
                simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hrs
              · exact hrs,
          fun j r' ends sq tos hop ts_p ts_v ts_e hs' hrs => by
            obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
            rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
            · exact h5 j r0 ends sq tos hop ts_p ts_v ts_e hs0 hrs
            · simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using
                h5 j r0 ends sq tos hop ts_p ts_v ts_e hs0 (by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hrs)⟩
      deferred_rows_sync := fun _ => or_deferred_rows_and_rows_ne_zero_local s.deferred_mask
      deferred_row_logged := fun j r' hs' hst hbit => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, s'', ev, nm] using
            List.mem_append_right l (List.mem_singleton_self ev)
        · have h1 := hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
          have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
            apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hlog := hq.deferred_row_logged j r' hs0 hst hbit
          rw [hdef_at hdm_ne] at hlog
          exact List.mem_append_left _ hlog
      deferred_tw_live := fun j r' hs' hst hbit => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · have hk : (deferRow armed).state = row.state ∧
              (deferRow armed).timers.time_wait = row.timers.time_wait ∧
              (deferRow armed).tw_at_far = row.tw_at_far := by
            rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;> exact ⟨rfl, rfl, rfl⟩
          exact TcpLayerTopInv.DeferredTwLive.frame hdtw hk.1 hk.2.1 hk.2.2
        · have h1 := hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
          have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
            apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hlog := hq.deferred_tw_live j r' hs0 hst hbit
          rw [hdef_at hdm_ne] at hlog
          exact hlog
      deferred_owed_imp := fun hne => by
        change ((s.deferred_mask ||| DEFERRED_ROWS) &&& DEFERRED_OWED) ≠ 0#u8 at hne
        rw [or_deferred_rows_and_owed_eq_local] at hne
        change 0 < s1.owed_len.val; rw [hs1_ol]
        exact hq.deferred_owed_imp hne
      deferred_mask_bits := deferred_mask_bits_or_rows_local s.deferred_mask hq.deferred_mask_bits
      deferred_at_far := fun h0 => absurd h0 (or_deferred_rows_ne_zero_local s.deferred_mask)
      reports_owed_sound := fun hr j r' hs' => by
        change s1.reports_owed = false at hr; rw [hs1_ro] at hr
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hq.reports_owed_sound hr j r0 hs0
      advice_owed_sound := fun ha j r' hs' => by
        change s1.advice_owed = false at ha; rw [hs1_ao] at ha
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hq.advice_owed_sound ha j r0 hs0
      pending_reports_match := by
        obtain ⟨hndp, hp2, hp3⟩ := hprs_rest
        refine ⟨prs, hprs', hndp, fun j r' hs' => by
            obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
            rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
              simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack, rowPendingReports] using hp2 j r0 hs0,
          fun nm' r => by
            rw [hp3 nm' r]
            constructor
            · rintro ⟨j, r0, hs0, hid, hr⟩
              refine ⟨j, if j = at_ then marked else r0, hslot_fwd j r0 hs0, ?_, ?_⟩
              · split
                · rename_i hit; cases selectedAt j r0 hs0 hit
                  simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid
                · exact hid
              · split
                · rename_i hit; cases selectedAt j r0 hs0 hit
                  simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, rowPendingReports] using hr
                · exact hr
            · rintro ⟨j, r', hs', hid, hr⟩
              obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
              rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
              · exact ⟨j, r0, hs0, hid, hr⟩
              · exact ⟨j, r0, hs0, by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid,
                  by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, rowPendingReports] using hr⟩⟩ }
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by rw [hsame]; exact hR
  have hact_back : ∀ j r' inc, ActiveRowInc mem laws s'' cs (l ++ [ev]) j r' inc →
      ∃ r0, ActiveRowInc mem laws s cs l j r0 inc ∧
        (r0 = r' ∨ (j = at_ ∧ r0 = row ∧ r' = marked)) := by
    intro j r' inc ⟨hs', hst, hlast, hm⟩
    obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
    rcases hrel0 with rfl | ⟨rfl, rfl, rfl⟩
    · exact ⟨r0, ⟨hs0, hst, hlast, rmi_same_host_local _ _ hsame.symm hm⟩, Or.inl rfl⟩
    · have live : r0.state ≠ .Closed := by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hst
      have last : (cs (slotRecordId j r0)).getLast? = some inc := by
        simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hlast
      have listening := (hRows.slot_wf j r0 hs0).listener
      have tuple := (hRows.slot_wf j r0 hs0).connected
      have oldMatch : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId j r0) r0 inc := by
        by_cases isListen : r0.state = .Listen
        · obtain ⟨_, oldInc, oldLast, read, _⟩ := listening isListen
          rw [last] at oldLast; obtain rfl := Option.some.inj oldLast; exact read
        · have isTuple : HasFourTuple r0.state := by
            cases state : r0.state <;> simp [HasFourTuple, state] at live isListen ⊢
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            oldInc, oldLast, read, _⟩ := tuple isTuple
          rw [last] at oldLast; obtain rfl := Option.some.inj oldLast; exact read
      exact ⟨r0, ⟨hs0, live, last, oldMatch⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
  have hRows' : RowsInv mem laws config key s'' cs (l ++ [ev]) :=
    { count_ok := by obtain ⟨n0, hn0, hcfg⟩ := hRows.count_ok; rw [hn] at hn0; obtain rfl := ok_inj hn0; exact ⟨n, hcnt', hcfg⟩
      gen_mono := fun j r' g hs' hg => by
        rw [hsame] at hg
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.gen_mono j r0 g hs0 hg
      cold_mask_sound := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.cold_mask_sound j r0 hs0
        · apply deferRow_cold_mask_sound_local
          have old := hRows.cold_mask_sound j r0 hs0
          rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩
          · exact old
          · refine ⟨old.1, fun active => old.2 ?_⟩
            simp only [coldRx, Bool.or_eq_true, Bool.false_eq_true] at active ⊢
            clear * - active; tauto
      live_no_reset := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.live_no_reset j r0 hs0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hRows.live_no_reset j r0 hs0 hne
      live_no_close_report := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.live_no_close_report j r0 hs0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hRows.live_no_close_report j r0 hs0 hne
      est_fin_none := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.est_fin_none j r0 hs0
      est_recv_fin := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.est_recv_fin j r0 hs0
      rx_shift_eq := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.rx_shift_eq j r0 hs0
      retrans_limits_wf := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.retrans_limits_wf j r0 hs0
      syn_una_iss_sync := fun j r' hs' hft => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.syn_una_iss_sync j r0 hs0 hft
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hft ⊢
          exact hRows.syn_una_iss_sync j r0 hs0 hft
      ts_offset_sync := fun j r' hs' hft => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.ts_offset_sync j r0 hs0 hft
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hft ⊢
          exact hRows.ts_offset_sync j r0 hs0 hft
      receive_shift_sync := fun j r' hs' hft => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.receive_shift_sync j r0 hs0 hft
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hft ⊢
          exact hRows.receive_shift_sync j r0 hs0 hft
      pre_sync_clean := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hRows.pre_sync_clean j r0 hs0
      send_max_le_buf := fun j r' hs' hft => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.send_max_le_buf j r0 hs0 hft
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hft ⊢
          exact hRows.send_max_le_buf j r0 hs0 hft
      reopen_no_syn_data := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.reopen_no_syn_data nm' hnm'
      listen_start_clean := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.listen_start_clean nm' hnm'
      all_syns_ws := fun nm' hnm' => by rw [hsame] at hnm'; exact hRows.all_syns_ws nm' hnm'
      slot_wf := fun j r' hs' => by
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        have h1 := (hRows.slot_wf j r0 hs0).recv_ring
        have h2 := (hRows.slot_wf j r0 hs0).send_ring
        have h3 := (hRows.slot_wf j r0 hs0).recv_storage
        have h4 := (hRows.slot_wf j r0 hs0).send_storage
        have hcl := (hRows.slot_wf j r0 hs0).closed
        have hli := (hRows.slot_wf j r0 hs0).listener
        have hft := (hRows.slot_wf j r0 hs0).connected
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · refine { (hRows.slot_wf j r0 hs0) with
            listener := fun hl => ?_
            connected := fun hf => ?_ }
          · obtain ⟨a, inc, b, hm, c⟩ := hli hl; exact ⟨a, inc, b, rmi_same_host_local _ _ hsame hm, c⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b,
              rmi_same_host_local _ _ hsame hm, c⟩
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId]
          refine { (hRows.slot_wf j r0 hs0) with
              closed := fun hc => absurd hc hlive
              listener := fun hl => ?_
              connected := fun hf => ?_ }
          · obtain ⟨a, inc, b, hm, c⟩ := hli hl
            refine ⟨by rw [armListen hl]; exact a, inc, b, ?_, c⟩
            simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using
              markedMatch _ _ (rmi_same_host_local _ _ hsame hm)
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, b, hm, c⟩ := hft hf
            have unaClock : armed.retrans.una_since.val ≤ r0.now.val := by
              rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩
              · exact a22
              · exact a22
            have probeClock : armed.retrans.probe_since = seq.FAR ∨
                armed.retrans.probe_since.val ≤ r0.now.val := by
              rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩
              · exact a29
              · dsimp only; split
                · split
                  · exact Or.inr preparedClock
                  · exact a29
                · exact a29
            exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, unaClock, a23, a24, a25, a26, a27, a28, probeClock, inc, b, by
                simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using
                  markedMatch _ _ (rmi_same_host_local _ _ hsame hm), c⟩
      closed_inc_ended := fun nm' hnm' inc hinc hno => by
        rw [hsame] at hnm'
        obtain ⟨he1, he2, he3⟩ := hRows.closed_inc_ended nm' hnm' inc hinc (fun ⟨j, r0, hs0, hst, hid, hm⟩ => by
          apply hno
          refine ⟨j, if j = at_ then marked else r0, hslot_fwd j r0 hs0, ?_, ?_, ?_⟩
          · split
            · rename_i hit; cases selectedAt j r0 hs0 hit
              simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hst
            · exact hst
          · split
            · rename_i hit; cases selectedAt j r0 hs0 hit
              simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid
            · exact hid
          · split
            · rename_i hit; cases selectedAt j r0 hs0 hit
              exact markedMatch _ _ (rmi_same_host_local _ _ hsame hm)
            · exact rmi_same_host_local _ _ hsame hm)
        exact ⟨he1, he2, fun hrec' =>
          let ⟨ha, hf⟩ := he3 (TcpLayerTopTimersReset.recoverable_back_of_own ⟨rfl, rfl⟩ rfl
            (by rw [← hci.clock_eq]; exact hclk_le) hrec')
          ⟨TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right ha,
           TcpLayerTopRecoverable.finishedAckOkCalls_append_right hf⟩⟩
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hf1 hf2 => by
        obtain ⟨r10, hs10, hr1⟩ := hslot_back i r1 hs1
        obtain ⟨r20, hs20, hr2⟩ := hslot_back j r2 hs2
        obtain ⟨state1, ends1, _⟩ := lookupFields hr1
        obtain ⟨state2, ends2, _⟩ := lookupFields hr2
        rw [state1] at hf1; rw [state2] at hf2; rw [ends1, ends2]
        exact hRows.unique_tcb i j r10 r20 hij hs10 hs20 hf1 hf2
      unique_listen := fun i j r1 r2 hij hs1 hs2 hl1 hl2 hp' => by
        obtain ⟨r10, hs10, hr1⟩ := hslot_back i r1 hs1
        obtain ⟨r20, hs20, hr2⟩ := hslot_back j r2 hs2
        obtain ⟨state1, ends1, bound1⟩ := lookupFields hr1
        obtain ⟨state2, ends2, bound2⟩ := lookupFields hr2
        rw [state1] at hl1; rw [state2] at hl2; rw [ends1, ends2] at hp'; rw [bound1, bound2]
        exact hRows.unique_listen i j r10 r20 hij hs10 hs20 hl1 hl2 hp'
      reopen_saved_sync := fun j r' inc ha htw => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hRows.reopen_saved_sync j r0 inc ha0 htw
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at htw ⊢
          exact hRows.reopen_saved_sync j r0 inc ha0 htw }
  have hnb' : NotBeforeInv mem laws s'' cs (l ++ [ev]) :=
    { rto_floor := fun j r' inc ha hne => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨rfl, rfl, rfl⟩
        · exact hnb.rto_floor j r0 inc ha0 hne
        · rcases armFields with same | ⟨_, oldTimer, deadline, _, shape, when, _⟩
          · simpa only [marked, same, deferRow] using
              hnb.rto_floor j r0 inc ha0 (by simpa only [marked, same, deferRow] using hne)
          · rw [frame]
            refine ⟨(effNow s now).val, preparedClock, ?_⟩
            have notListen : r0.state ≠ .Listen := fun listen =>
              hne (by simpa only [marked, armListen listen, deferRow] using oldTimer)
            have isTuple : HasFourTuple r0.state := by
              cases state : r0.state <;> simp [HasFourTuple, state] at hlive notListen ⊢
            have tuple := (hRows.slot_wf j r0 ha0.1).connected
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, minimum, _⟩ := tuple isTuple
            have bound : min ((effNow s now).val + r0.rtt.rto.val) seq.FAR.val ≤ deadline.val := by
              rw [when]
              split
              · rw [oldTimer]
                exact min_le_right _ _
              · exact le_rfl
            simpa only [shape, deferRow, max_eq_right minimum] using bound
      persist_floor := fun j r' inc ha hne => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.persist_floor j r0 inc ha0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hnb.persist_floor j r0 inc ha0 hne
      persist_at_una := fun j r' inc ha => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        have wake := (hnb.persist_at_una j r0 inc ha0).clock_mono (after := s1.clock)
          (by rw [hs1_clk]; exact hclk_le)
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [PersistWake, frame, deferRow, conn.Conn.retrans, conn.Conn.timers, persist] using wake
      time_wait_exact := fun j r' inc ha htw => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.time_wait_exact j r0 inc ha0 htw
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at htw ⊢
          exact hnb.time_wait_exact j r0 inc ha0 htw
      time_wait_only := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.time_wait_only j r0 hs0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hnb.time_wait_only j r0 hs0 hne
      user_timeout_valid := fun j r' hs' hcl => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.user_timeout_valid j r0 hs0 hcl
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hcl ⊢
          exact hnb.user_timeout_valid j r0 hs0 hcl
      idle_positive_and_eligible := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.idle_positive_and_eligible j r0 hs0 hne
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] at hne ⊢
          exact hnb.idle_positive_and_eligible j r0 hs0 hne
      idle_deadlines_exact := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [KaOwedDue, frame, deferRow, conn.Conn.retrans, conn.Conn.timers, idle, keepAliveDeadline, userTimeoutDeadline] using hnb.idle_deadlines_exact j r0 hs0
      rtt_min_floor := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, persist, timeWait, idle, ack] using hnb.rtt_min_floor j r0 hs0
      timers_wake_eq := fun j r' hs' => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hnb.timers_wake_eq j r0 hs0
        · rcases armFields with same | ⟨_, _, _, _, shape, _, settled⟩
          · simpa only [marked, same, deferRow] using hnb.timers_wake_eq j r0 hs0
          · simpa only [frame, shape, deferRow] using settled }
  have hready_defer : ∀ r0 : conn.Conn Bf Rn, RowReadyOrDeferred (deferRow r0) := fun r0 =>
    Or.inr (deferRow_cold_bit_local r0.cold_mask)
  have hdue' : DueInv mem laws s'' cs (l ++ [ev]) :=
    { owed_conn_replies := fun j r' inc ha hne => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hdue.owed_conn_replies j r0 inc ha0 hne
        · exact hready_defer armed
      active_open_syn_due := fun j r' inc ha hst hnx => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hdue.active_open_syn_due j r0 inc ha0 hst hnx).imp id
            (fun ⟨hu, hr⟩ => ⟨hu, hr.imp id (fun hf => by
              change seq.FAR.val ≤ s1.clock.val + max 1000 r0.rtt.rto.val; rw [hs1_clk]; omega)⟩)
        · exact Or.inl (hready_defer armed)
      ack_deadline_armed := fun j r' inc idx rx ha hrx hneed hnot => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        obtain ⟨h1, h2, h3, hr⟩ := hdue.ack_deadline_armed j r0 inc idx rx ha0 hrx hneed hnot
        rcases hr0 with rfl | ⟨rfl, rfl, rfl⟩
        · refine ⟨h1, h2, h3, ?_⟩
          rcases hr with ha1 | ⟨hb1, hb2, hdef | hclk⟩ | hc1
          · exact Or.inl ha1
          · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)⟩)
          · exact Or.inr (Or.inl ⟨hb1, hb2, Or.inr (by change rx.t + TcpProtoSpec.ackDelayMs ≤ s1.clock.val; rw [hs1_clk]; omega)⟩)
          · exact Or.inr (Or.inr hc1)
        · simp only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers, slotRecordId, ack]
          refine ⟨h1, h2, h3, ?_⟩
          rcases hr with ⟨hao, _⟩ | ⟨hb1, _, hdef | hclk⟩ | hc1
          · refine Or.inr (Or.inl ⟨hao, deferRow_cold_bit_local r0.cold_mask, ?_⟩)
            by_cases hlt : (effNow s now).val < rx.t + TcpProtoSpec.ackDelayMs
            · refine Or.inl ⟨(effNow s now).val, ?_, ?_, hlt⟩
              · simpa only [ev, nm, slotRecordId] using List.mem_append_right l (List.mem_singleton_self ev)
              · have hrx_le : rx.t ≤ s.clock.val := by
                  have hmem_proto : TcpProtoSpec.Event.received rx ∈ inc.proto := List.mem_of_getElem? hrx
                  obtain ⟨ent, hent_mem, hent_eq⟩ := List.mem_filterMap.1 hmem_proto
                  have hent_t : ent.time = rx.t := by
                    cases ent with
                    | received x _ => cases hent_eq; rfl
                    | wire ev0 => cases ev0 <;> cases hent_eq; rfl
                    | user _ c => cases c <;> cases hent_eq
                    | _ => cases hent_eq
                  have hle_ent := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hci.host_time_le
                    ha0.2.2.2.in_names inc (List.mem_of_getLast? ha0.2.2.1) ent hent_mem
                  omega
                exact le_trans hrx_le hclk_le
            · exact Or.inr (by change rx.t + TcpProtoSpec.ackDelayMs ≤ s1.clock.val; rw [hs1_clk]; omega)
          · exact Or.inr (Or.inl ⟨hb1, deferRow_cold_bit_local r0.cold_mask,
              Or.inl (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)⟩)
          · exact Or.inr (Or.inl ⟨hb1, deferRow_cold_bit_local r0.cold_mask,
              Or.inr (by change rx.t + TcpProtoSpec.ackDelayMs ≤ s1.clock.val; rw [hs1_clk]; omega)⟩)
          · exact Or.inr (Or.inr hc1)
      unacked_rto_armed := fun j r' inc t0 ha ht0 => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        obtain ⟨hlt, hr⟩ := hdue.unacked_rto_armed j r0 inc t0 ha0 ht0
        change r'.send.una.val < r'.send.max.val ∧
          (RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
            RtoProgressClock r' s1.clock)
        rw [hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact ⟨hlt, hr.imp id (fun h => h.imp id (fun hf => hf.clock_mono hclk_le))⟩
        · exact ⟨by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hlt, Or.inl (hready_defer armed)⟩
      unacked_retransmit_armed := fun j r' inc ha hlt => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        change r'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock r' s1.clock ∨
          r'.state = .Listen
        rw [hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hdue.unacked_retransmit_armed j r0 inc ha0 hlt).imp id
            (fun h => h.imp (fun bound => bound.clock_mono hclk_le) id)
        · rcases armFields with same | ⟨noFlight, _, _, _, shape, _, _⟩
          · have hlt0 : r0.send.una.val < r0.send.max.val := by
              simpa only [marked, same, deferRow] using hlt
            rcases hdue.unacked_retransmit_armed j r0 inc ha0 hlt0 with h1 | h2 | h4
            · exact Or.inl (by simpa only [marked, same, deferRow] using h1)
            · exact Or.inr (Or.inl (by
                simpa only [marked, same, deferRow, RtoProgressClock] using h2.clock_mono hclk_le))
            · exact Or.inr (Or.inr (by simpa only [marked, same, deferRow] using h4))
          · exact absurd hlt (by
              simp only [marked, shape, deferRow, conn.Conn.send, noFlight, lt_irrefl,
                not_false_eq_true])
      zwp_armed := fun j r' inc bb ha hpw hlen => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        change (r'.send.una = r'.send.next →
            RowReadyOrDeferred r' ∨ r'.timers.persist ≠ seq.FAR ∨
              (r'.send.una.val < r'.send.max.val ∧ r'.timers.retransmit ≠ seq.FAR) ∨
              RtoProgressClock r' s1.clock) ∧
          (r'.send.una.val < r'.send.next.val →
            RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
              RtoProgressClock r' s1.clock)
        rw [hs1_clk]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · obtain ⟨hz1, hz2⟩ := hdue.zwp_armed j r0 inc bb ha0 hpw hlen
          exact ⟨fun he => (hz1 he).imp id (fun h => h.imp id (fun h2 => h2.imp id (fun hf => hf.clock_mono hclk_le))),
                 fun hl => (hz2 hl).imp id (fun h => h.imp id (fun hf => hf.clock_mono hclk_le))⟩
        · exact ⟨fun _ => Or.inl (hready_defer armed), fun _ => Or.inl (hready_defer armed)⟩
      fin_queued_progress := fun j r' inc ha hfin => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hdue.fin_queued_progress j r0 inc ha0 hfin).imp id
            (fun h => h.imp id (fun h2 => h2.imp id (fun hf => by
              change seq.FAR.val ≤ s1.clock.val + max 1000 r0.rtt.rto.val; rw [hs1_clk]; omega)))
        · exact Or.inl (hready_defer armed)
      fin_queued_ready := fun j r' inc ha hfin huna hbuf hfree => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hdue.fin_queued_ready j r0 inc ha0 hfin huna hbuf hfree
        · exact hready_defer armed
      unsent_progress := fun j r' inc ha hft hns hbuf huna => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hdue.unsent_progress j r0 inc ha0 hft hns hbuf huna).imp id
            (fun h => h.imp id (fun hf => by
              change seq.FAR.val ≤ s1.clock.val + max 1000 r0.rtt.rto.val; rw [hs1_clk]; omega))
        · exact Or.inl (hready_defer armed)
      pending_reset_tracked := fun j r' hs' hne => by
        obtain ⟨r0, hs0, hr0⟩ := hslot_back j r' hs'
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hdue.pending_reset_tracked j r0 hs0 hne
        · exact absurd (hRows.live_no_reset j r0 hs0 hlive)
            (by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hne)
      pending_report_pullable := fun j r' inc ha hnp => by
        obtain ⟨r0, ha0, hr0⟩ := hact_back j r' inc ha
        change r'.reports.pending = true ∧ s1.reports_owed = true
        rw [hs1_ro]
        rcases hr0 with rfl | ⟨_, rfl, rfl⟩
        · exact hdue.pending_report_pullable j r0 inc ha0 hnp
        · simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hdue.pending_report_pullable j r0 inc ha0
            (by simpa only [frame, deferRow, conn.Conn.retrans, conn.Conn.timers] using hnp) }
  have hAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) [ev] := by
    intro e he t' ht'
    simp only [List.mem_singleton] at he; subst he
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]; exact (Option.some.inj ht').symm
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci]
    exact TcpLayerTopRecoverable.onTime_of_rel_same_host hci hClk' hQ' hR hRows hRows' hsame hclk_le
      (by change s1.clock.val ≤ (effNow s now).val; rw [hs1_clk]) hKept'.allowed.2.2.2.2.1
  exact ⟨s'', armed, hdef_eq, arm, (hslot_iff at_ marked).mpr (Or.inl ⟨rfl, rfl⟩),
    hcnt'.trans hn.symm,
    fun j hj => by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j = _; rw [hread' j]; simp [hj],
    hs1_clk,
    ⟨hKept', hClk', hQ', ⟨cs, hR', hRows', hnb', hdue'⟩,
      hsame.symm ▸ hRel.no_wire_close, hsame.symm ▸ hRel.no_rtt_cleared, hsame.symm ▸ hRel.open_first⟩,
    hR', hRows', hnb', hdue', hAt, hOnTime⟩

end RowDeferredPlus

end TcpLayerTopRowsInvPlusPrepare
