import TcpLayerTopHandshakeSynRecvEndNextListenSlot
import TcpLayerTopHandshakeSynRecvEndNextResumed

/-! # A SYN-RECEIVED reopened from TIME-WAIT back to TIME-WAIT: the step's facts

`endNextStep_restore` builds `EndNextStep` for the return to TIME-WAIT: the
row after is `restoredRow` (the row `arrive.Conn.restore_time_wait` makes) and
the next log is `resumedNext`, the TIME-WAIT log without the SYN that reopened
it. The TIME-WAIT log and the saved state come from
`RowsInv.reopen_saved_sync` (`SavedTw`).

It takes as hypotheses what the invariant and the Rust do not give yet
(board, Worker 2, 18:05 and 18:27): of the invariant, the saved state's
timestamp offset, receive shift, shifts, MSS bound and settings bounds, the
TIME-WAIT log's phase, SYN acknowledged, owed replies and pending ACKs, sent
bytes after `row.now`, SYNs' window scale, and that the SYN-RECEIVED log is
not a resumed one; of the row, its cold mask, Karn sample, SACK runs,
keep-alive state, unacknowledged count and (v2.1) `last_send`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs
open TcpLayerTopHandshakeSynRecvToListen TcpLayerTopHandshakeSynRecvResumed
open TcpLayerTopHandshakeSynRecvEndNextListenSlot TcpLayerTopHandshakeSynRecvEndNextResumed

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextRestoreSlot

/-! ## The record's logs -/

theorem linked_last_follows {M : Type} :
    ∀ (before : Option (Conn M)) (xs : List (Inc M)) (c d : Inc M),
      Linked before ((xs ++ [c, d]).map Inc.toConn) →
      Follows ((xs.getLast?.map Inc.toConn).or before) c.toConn d.toConn
  | before, [], c, d, h => by
    simp only [List.nil_append, List.map_cons, List.map_nil, Linked] at h
    simpa using h.1
  | before, [a], c, d, h => by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Linked] at h
    simpa using h.2.1
  | before, a :: b :: t, c, d, h => by
    simp only [List.cons_append, List.map_cons] at h
    have := linked_last_follows (some a.toConn) (b :: t) c d (by simpa using h.2)
    have hgl : ((a :: b :: t).getLast?.map Inc.toConn) = ((b :: t).getLast?.map Inc.toConn) := by
      rw [List.getLast?_cons_cons]
    rw [hgl]
    cases ht : (b :: t).getLast? with
    | none => simp at ht
    | some e => rw [ht] at this; simpa using this

theorem incReopens_last_pair {M Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} :
    ∀ (xs : List (Inc M)) (b c : Inc M), IncReopens cfgOf secret tolPpm (xs ++ [b, c]) →
      c.start = .reopened → ∀ net, network b.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm b.agreed b.proto c.agreed c.proto []
  | [], b, c, h, hs, net, hnet => by
    simp only [List.nil_append] at h
    have := h.1 hs net hnet
    simpa [resumedOwn, entries, proj] using this
  | a :: t, b, c, h, hs, net, hnet => by
    simp only [List.cons_append] at h
    cases t with
    | nil => exact incReopens_last_pair [] b c h.2 hs net hnet
    | cons e t' => exact incReopens_last_pair (e :: t') b c (by simpa using h.2) hs net hnet

private theorem and_eq_far_iff (a b : U64) :
    (a &&& b) = seq.FAR ↔ a = seq.FAR ∧ b = seq.FAR := by
  constructor
  · intro h
    have hbv : (a.bv &&& b.bv) = seq.FAR.bv := congrArg UScalar.bv h
    have hfar : seq.FAR.bv = BitVec.allOnes 64 := by
      simp [seq.FAR, core.num.U64.MAX]; decide
    rw [hfar] at hbv
    have ha : a.bv = BitVec.allOnes 64 := by
      ext i
      have hi := congrArg (fun x => x[i]) hbv
      simp only [BitVec.getElem_and, BitVec.getElem_allOnes, Bool.and_eq_true] at hi
      rw [BitVec.getElem_allOnes]; exact hi.1
    have hb : b.bv = BitVec.allOnes 64 := by
      ext i
      have hi := congrArg (fun x => x[i]) hbv
      simp only [BitVec.getElem_and, BitVec.getElem_allOnes, Bool.and_eq_true] at hi
      rw [BitVec.getElem_allOnes]; exact hi.2
    exact ⟨UScalar.eq_of_val_eq (by change a.bv.toNat = seq.FAR.bv.toNat; rw [ha, hfar]),
           UScalar.eq_of_val_eq (by change b.bv.toNat = seq.FAR.bv.toNat; rw [hb, hfar])⟩
  · rintro ⟨rfl, rfl⟩
    apply UScalar.eq_of_val_eq
    change (seq.FAR.bv &&& seq.FAR.bv).toNat = seq.FAR.bv.toNat
    simp

/-! ## The TIME-WAIT row's slot -/

section RestoredSlot

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {row : conn.Conn Bf Rn} {prev inc : Inc Msg}

/-- `SlotWf` of the TIME-WAIT row against the resumed log. -/
theorem restoredRow_slotWf {last : Option (Inc Msg)} {l l' : List (CallsEv Msg)} {nm : Nat}
    (tws : conn.TimeWaitSaved) (mask : U8) (w : U64)
    (hsv : SavedTw laws config key row inc prev) (hst : row.state = .SynReceived)
    (hwf : SlotWf laws config last l nm row)
    (hm' : RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm (restoredRow row tws mask w)
      (resumedNext prev inc))
    (hshifts : row.reopen.saved.agreed.send_shift.val ≤ 14 ∧ row.reopen.saved.agreed.receive_shift.val ≤ 14)
    (hka : row.reopen.saved.keep_alive_ms = seq.FAR ∨
      (1 ≤ row.reopen.saved.keep_alive_ms.val ∧ row.reopen.saved.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut : row.reopen.saved.user_timeout_ms = seq.FAR ∨
      (1 ≤ row.reopen.saved.user_timeout_ms.val ∧ row.reopen.saved.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) (restoredRow row tws mask w)) :
    SlotWf laws config (some (resumedNext prev inc)) l' nm (restoredRow row tws mask w) := by
  unfold SavedTw at hsv
  dsimp only at hsv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, s15, _, s17, s18, s19, s20, s21, _, _, _, _, s26, s27, s28, s29, s30, s31, s32, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s50, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s69, s70, s71, _⟩ := hsv
  obtain ⟨at', hfin, _, hat_lt⟩ := s15
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  unfold SlotWf at hwf ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, a9, a10, _, _, _, _, _, hF⟩ := hwf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b17, _, _, _, b21, b22, b23, b24, b25, _, _,
    _, b29, _, _, _, hgen⟩ := hF hft
  refine ⟨ringWf_clear _ _ a1, ringWf_clear _ _ a2, a3, a4, a5, a6, hsack,
    runsInv_empty _ _ _ _, a9, a10, hka, hut, ?_, (fun h => by cases h), (fun h => by cases h),
    fun _ => ⟨s17, Nat.le_of_lt s18, Nat.le_refl _, Nat.le_refl _, s19,
      by show row.reopen.saved.send_max.val - row.reopen.saved.send_max.val ≤ 1073741826; omega, s21, s20,
      hshifts.1, hshifts.2, s26, Nat.le_of_lt s27, s28, s29, s30, s32, b17, s69, s70, s71, b21,
      b22, b23, b24, b25, s50, ?_, ?_, b29, resumedNext prev inc, rfl, hm', hgen⟩⟩
  · show (if (row.reopen.saved.keep_alive_ms &&& row.reopen.saved.user_timeout_ms) = seq.FAR
        then conn.Idle.Off else conn.Idle.On) = conn.Idle.Off ↔
        (row.reopen.saved.keep_alive_ms = seq.FAR ∧ row.reopen.saved.user_timeout_ms = seq.FAR)
    rw [← and_eq_far_iff]
    by_cases h : (row.reopen.saved.keep_alive_ms &&& row.reopen.saved.user_timeout_ms) = seq.FAR
    · simp [h]
    · simp [h]
  · intro at'' h''
    have h3 : row.reopen.saved.send_fin = conn.Fin.Sent at'' := h''
    rw [hfin] at h3; cases h3
    refine ⟨fun h => absurd h ?_, fun _ => rfl⟩
    show ¬ row.reopen.saved.send_max.val ≤ at'.val
    omega
  · show row.reopen.saved.recv_edge.val - row.reopen.saved.recv_next.val ≤
      ((bufLaw laws).view row.recv.buffer.storage).length - (0#usize : Usize).val
    rw [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
    exact s31

/-- `NotBeforeInv`'s facts of the TIME-WAIT row's slot. -/
theorem restoredRow_timers (tws : conn.TimeWaitSaved) (mask : U8) (w : U64)
    (hsv : SavedTw laws config key row inc prev)
    (y : Rx) (my : RecvMore) (hlast : prev.log.getLast? = some (.entry (.received y my)))
    (hw : w.val = row.reopen.saved.time_wait_at.val)
    (hkao : row.keep_alive_owed = conn.KeepAlive.No) :
    let R := restoredRow row tws mask w
    let d := resumedNext prev inc
    R.timers.retransmit = seq.FAR ∧ R.timers.persist = seq.FAR ∧ R.timers.idle = seq.FAR ∧
    R.user_timeout_at = seq.FAR ∧
    (R.timers.time_wait.val =
      min (TcpProtoSpec.twAnchor d.agreed d.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      R.reopen.tw_at_far =
        decide (TcpProtoSpec.twAnchor d.agreed d.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
    (R.timers.idle.val = min R.keep_alive_at.val R.user_timeout_at.val ∧
      (R.keep_alive_ms = seq.FAR → R.keep_alive_owed = conn.KeepAlive.No) ∧
      (R.idle = conn.Idle.Off →
        R.keep_alive_at = seq.FAR ∧ R.user_timeout_at = seq.FAR ∧
        R.keep_alive_owed = conn.KeepAlive.No) ∧
      (R.idle = conn.Idle.On →
        R.keep_alive_at.val = keepAliveDeadline R ∧ R.user_timeout_at.val = userTimeoutDeadline R)) ∧
    R.timers.wake.val =
      min R.timers.retransmit.val (min R.timers.ack.val (min R.timers.time_wait.val
        (min R.timers.persist.val R.timers.idle.val))) := by
  intro R d
  unfold SavedTw at hsv
  dsimp only at hsv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s39, s40, _⟩ := hsv
  have hP : d.proto = prev.proto.dropLast := resumedNext_proto prev inc y my hlast
  have hNONE : conn.Timers.NONE.retransmit = seq.FAR ∧ conn.Timers.NONE.persist = seq.FAR ∧
      conn.Timers.NONE.ack = seq.FAR ∧ conn.Timers.NONE.idle = seq.FAR := by
    unfold conn.Timers.NONE; exact ⟨rfl, rfl, rfl, rfl⟩
  have hrt : R.timers.retransmit = seq.FAR := hNONE.1
  have hpe : R.timers.persist = seq.FAR := hNONE.2.1
  have hak : R.timers.ack = seq.FAR := hNONE.2.2.1
  have hid : R.timers.idle = seq.FAR := hNONE.2.2.2
  have htw : R.timers.time_wait = row.reopen.saved.time_wait_at := rfl
  have hwk : R.timers.wake = w := rfl
  have hkaR : R.keep_alive_at = seq.FAR := rfl
  have hutR : R.user_timeout_at = seq.FAR := rfl
  have hkoR : R.keep_alive_owed = conn.KeepAlive.No := hkao
  have hstR : R.state = .TimeWait := rfl
  refine ⟨hrt, hpe, hid, hutR, ⟨by rw [htw, hP]; exact s39, by rw [hP]; exact s40⟩,
    ⟨by rw [hid, hkaR, hutR, Nat.min_self], fun _ => hkoR, fun _ => ⟨hkaR, hutR, hkoR⟩,
      fun _ => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [hkaR]
    unfold keepAliveDeadline
    rw [hstR]
    simp
  · rw [hutR]
    unfold userTimeoutDeadline
    rw [hstR]
    simp
  · rw [hrt, hak, htw, hpe, hid, hwk, hw]
    have hle : row.reopen.saved.time_wait_at.val ≤ seq.FAR.val := by
      rw [s39]; exact Nat.min_le_right _ _
    rw [Nat.min_self, Nat.min_eq_left hle, Nat.min_eq_right hle, Nat.min_eq_right hle]

end RestoredSlot

/-- `IncReopens` of the record's logs after the return to TIME-WAIT. -/
theorem restore_reopens {config : memory.Config} {key : Std.Array U8 32#usize}
    {pre : List (Inc Msg)} {prev inc : Inc Msg} {x : Rx} {m : RecvMore} (net : Network)
    (hro : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [prev, inc]))
    (hreop : inc.start = .reopened) (hnres : inc.start.isResumed = false)
    (hact : x.d.action = .toListen) (hnet : network prev.pair = some net)
    (hv' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (inc.proto ++ [.received x]))
    (hvold : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 prev.agreed
      prev.proto.dropLast) :
    IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
      ((pre ++ [prev]) ++ [endInc inc x m, resumedNext prev inc]) := by
  refine incReopens_end_next inc (endInc inc x m) (resumedNext prev inc) (pre ++ [prev])
    (by rw [List.append_assoc]; exact hro) hnres rfl (fun h => by cases h) ?_
  intro b hb _ net' hnet'
  have hgl : (pre ++ [prev]).getLast? = some prev := List.getLast?_concat
  rw [hgl] at hb
  obtain rfl := Option.some.inj hb
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have hold := incReopens_last_pair pre prev inc hro hreop net hnet
  have h := reopenOkUntimed_snoc_toListen (tcpLocalConfigOf config.receive_bytes) key net 0
    prev.agreed prev.proto inc.agreed inc.proto x hold hact hv' hvold
  have hro' : proj (entries (resumedOwn [(resumedNext prev inc).toConn])) = [] := rfl
  have hp : (endInc inc x m).proto = inc.proto ++ [.received x] := proto_snoc_rx inc.toConn x m
  rw [hro', hp]
  exact h

/-- `DueInv`'s facts of the TIME-WAIT row's slot. -/
theorem restoredRow_due {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row : conn.Conn Bf Rn} {prev inc : Inc Msg} {s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {nm : Nat}
    (tws : conn.TimeWaitSaved) (mask : U8) (w : U64)
    (hsv : SavedTw laws config key row inc prev)
    (y : Rx) (my : RecvMore) (hlast : prev.log.getLast? = some (.entry (.received y my)))
    (howedR : owedReplies prev.agreed prev.proto.dropLast = [])
    (hnoack : ∀ idx rx, prev.proto.dropLast[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck prev.agreed (prev.proto.dropLast.take idx) rx = true →
      ∃ k tx, idx < k ∧ prev.proto.dropLast[k]? = some (.sent tx) ∧
        TcpProtoSpec.acksRx prev.agreed (prev.proto.dropLast.take idx) rx tx = true) :
    let R := restoredRow row tws mask w
    let d := resumedNext prev inc
    (TcpProtoSpec.owedReplies d.agreed d.proto ≠ [] → RowReadyOrDeferred R) ∧
    (∀ idx rx, d.proto[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck d.agreed (d.proto.take idx) rx = true →
      (∀ k tx, idx < k → d.proto[k]? = some (.sent tx) →
        TcpProtoSpec.acksRx d.agreed (d.proto.take idx) rx tx = false) →
      R.state ≠ .Closed ∧ R.state ≠ .Listen ∧ R.state ≠ .SynSent ∧
      ((R.ack_owed = true ∧ R.owes = true) ∨
       (R.ack_owed = true ∧ (R.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
         (AckDeferredBelow l nm rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ s'.clock.val)) ∨
       (R.timers.ack ≠ seq.FAR ∧ R.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))) ∧
    (∀ t0, TcpProtoSpec.earliestOutstanding d.agreed d.proto = some t0 →
      R.send.una.val < R.send.max.val ∧
      (RowReadyOrDeferred R ∨ R.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 R.rtt.rto.val)) ∧
    (R.send.fin = conn.Fin.Queued →
      RowReadyOrDeferred R ∨ R.send.una.val < R.send.max.val ∨ R.timers.persist ≠ seq.FAR ∨
      seq.FAR.val ≤ s'.clock.val + max 1000 R.rtt.rto.val) := by
  intro R d
  unfold SavedTw at hsv
  dsimp only at hsv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, s15, _, _, _, _, _, _, _, s23, s24, _⟩ := hsv
  obtain ⟨at', hfin, _, _⟩ := s15
  have hP : d.proto = prev.proto.dropLast := resumedNext_proto prev inc y my hlast
  have hA : d.agreed = prev.agreed := rfl
  refine ⟨fun h => absurd (by rw [hP, hA]; exact howedR) h, ?_, ?_, ?_⟩
  · intro idx rx hidx hneeds hno
    rw [hP] at hidx hneeds hno
    obtain ⟨k, tx, hik, hk, hacks⟩ := hnoack idx rx hidx hneeds
    have h2 : TcpProtoSpec.acksRx prev.agreed (prev.proto.dropLast.take idx) rx tx = false :=
      hno k tx hik hk
    rw [h2] at hacks
    cases hacks
  · intro t0 h
    rw [hP, hA] at h
    unfold earliestOutstanding at h
    simp [s23, s24] at h
  · intro h
    have h' : row.reopen.saved.send_fin = conn.Fin.Queued := h
    rw [hfin] at h'
    cases h'

theorem restoredRow_now {Bf Rn : Type} (row : conn.Conn Bf Rn) (tws : conn.TimeWaitSaved)
    (mask : U8) (w : U64) : (restoredRow row tws mask w).now = row.now := rfl

/-- Facts of the TIME-WAIT row itself for its slot. -/
theorem restoredRow_rows {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {row : conn.Conn Bf Rn} {prev inc : Inc Msg} {s' : Tcp M Bf Rn Rw Ow}
    (tws : conn.TimeWaitSaved) (mask : U8) (w : U64)
    (hsv : SavedTw laws config key row inc prev)
    (hmask : (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val)) :
    let R := restoredRow row tws mask w
    R.state ≠ .Closed ∧ R.state ≠ .SynSent ∧ R.state ≠ .Listen ∧ (R.state ≠ .TimeWait → False) ∧
    ((R.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) ∧
    (((R.state = .SynSent ∨ R.state = .SynReceived) → R.send.una = R.send.iss) ∧
      (R.send.una = R.send.iss →
        R.state = .SynSent ∨ R.state = .SynReceived ∨ R.state = .FinWait1)) ∧
    ((R.state = .Closed → R.recv.edge.val - R.recv.next.val ≤ 1073741824) ∧
      (R.state = .Listen →
        R.send.fin = conn.Fin.None ∧ R.recv.fin = false ∧ R.recv.buffer.len = 0#usize ∧
        R.recv.edge.val - R.recv.next.val ≤ 1073741824) ∧
      (R.state = .SynSent →
        R.recv.fin = false ∧ R.recv.buffer.len = 0#usize ∧ R.send.max.val ≤ R.send.iss.val + 1 ∧
        R.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val)) ∧
    (R.send.max.val ≤ textStart R + R.send.buffer.len.val +
      (match R.send.fin with | .Sent at' => if R.send.una.val ≤ at'.val then 1 else 0 | _ => 0)) ∧
    ¬ (0 < R.send.buffer.len.val) := by
  intro R
  unfold SavedTw at hsv
  dsimp only at hsv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s18, _⟩ := hsv
  have hst : R.state = .TimeWait := rfl
  have hlen : R.send.buffer.len.val = 0 := rfl
  have hts_R : textStart R = row.reopen.saved.send_max.val := by
    show max row.reopen.saved.send_max.val (row.reopen.saved.send_iss.val + 1) = _
    omega
  have huna : R.send.una = row.reopen.saved.send_max := rfl
  have hiss : R.send.iss = row.reopen.saved.send_iss := rfl
  have hmax : R.send.max = row.reopen.saved.send_max := rfl
  refine ⟨(by rw [hst]; intro h; cases h), (by rw [hst]; intro h; cases h),
    (by rw [hst]; intro h; cases h), fun h => h hst,
    (fun h => by rw [← hmask]; exact h), ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_, by rw [hlen]; exact Nat.lt_irrefl 0⟩
  · rw [hst] at h; rcases h with h | h <;> cases h
  · rw [huna, hiss] at h
    exact absurd (congrArg UScalar.val h) (Nat.ne_of_gt s18)
  · rw [hst] at h; cases h
  · rw [hst] at h; cases h
  · rw [hst] at h; cases h
  · rw [hts_R, hlen, hmax]
    omega

/-! ## `EndNextStep` for the return to TIME-WAIT -/

theorem endNextStep_restore_diag {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {at_ : Usize} {row : conn.Conn Bf Rn}
    {pre : List (Inc Msg)} {prev inc : Inc Msg} {x : Rx} {m : RecvMore}
    (tws : conn.TimeWaitSaved) (mask : U8) (w : U64)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hclk : ClockInv mem laws config.receive_bytes key s l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = pre ++ [prev, inc])
    (hreop : inc.start = .reopened)
    (hsv : SavedTw laws config key row inc prev)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hinc1_ok : (endInc inc x m).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (hinc1_closed : ∃ net, network inc.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries (endInc inc x m).log) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries (endInc inc x m).log) inc.start.isReopened)
    (hinc1_syns : TcpProtoSpec.crossingSyns (endInc inc x m).proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hclk' : s'.clock.val = max now.val s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some (restoredRow row tws mask w)))
    -- `restore_time_wait_spec`.
    (hw : w.val = row.reopen.saved.time_wait_at.val)
    (hmask : (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    -- Facts the invariant does not keep yet (board, Worker 2, 18:05 and 18:27).
    (hnres : inc.start.isResumed = false)
    (hts : let net := match row.ends.network with
        | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
        | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
      row.reopen.saved.send_cold.ts_offset.val =
        (tcpTsOffset key net (UInt16.ofNat row.ends.local_port.val)
          (UInt16.ofNat row.ends.remote_port.val)) % 4294967296)
    (hrsh : row.reopen.saved.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val)
    (hshifts : row.reopen.saved.agreed.send_shift.val ≤ 14 ∧ row.reopen.saved.agreed.receive_shift.val ≤ 14)
    (hka : row.reopen.saved.keep_alive_ms = seq.FAR ∨
      (1 ≤ row.reopen.saved.keep_alive_ms.val ∧ row.reopen.saved.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut : row.reopen.saved.user_timeout_ms = seq.FAR ∨
      (1 ≤ row.reopen.saved.user_timeout_ms.val ∧ row.reopen.saved.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hphase : phase prev.agreed prev.proto.dropLast = .synchronized)
    (hsynAcked : (sndState prev.agreed prev.proto.dropLast).synAcked = true)
    (howedR : owedReplies prev.agreed prev.proto.dropLast = [])
    (hnoack : ∀ idx rx, prev.proto.dropLast[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck prev.agreed (prev.proto.dropLast.take idx) rx = true →
      ∃ k tx, idx < k ∧ prev.proto.dropLast[k]? = some (.sent tx) ∧
        TcpProtoSpec.acksRx prev.agreed (prev.proto.dropLast.take idx) rx tx = true)
    (hsent : ∀ t, row.now.val ≤ t →
      bytesSent prev.proto.dropLast t = bytesSent prev.proto.dropLast row.now.val)
    (hmss : row.reopen.saved.agreed.receive_mss.val + 20 ≤ 1480)
    (hsyns : TcpProtoSpec.crossingSyns prev.proto.dropLast = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns prev.proto.dropLast, ∀ s2 ∈ TcpProtoSpec.ourSyns prev.proto.dropLast,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns prev.proto.dropLast, ∀ s2 ∈ TcpProtoSpec.peerSyns prev.proto.dropLast,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    -- Facts of the row `restore_time_wait` does not set yet (board, Worker 2, 18:05 and 18:27).
    (hcold : ColdMaskSound (restoredRow row tws mask w))
    (hkarn : row.karn.active = false)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) (restoredRow row tws mask w))
    (hkao : row.keep_alive_owed = conn.KeepAlive.No)
    (hunack : row.recv.unacknowledged.val ≤ (ackAllowance prev.agreed prev.proto.dropLast).1 ∧
      ((ackAllowance prev.agreed prev.proto.dropLast).2 = true → row.recv.unacknowledged = 0#u8))
    (halive : (restoredRow row tws mask w).probes_unanswered.val ≤
        keepAlivesUnanswered prev.agreed prev.proto.dropLast ∧
      ((restoredRow row tws mask w).idle = conn.Idle.On →
        (∀ r ∈ (rxs prev.proto.dropLast).filter (fun r => r.d.action == .process),
          r.t ≤ (restoredRow row tws mask w).last_heard.val) ∧
        (∀ r ∈ (rxs prev.proto.dropLast).filter (fun r => r.d.action == .process),
          r.t ≤ (restoredRow row tws mask w).keep_alive_from.val) ∧
        (∀ t0, lastKeepAliveTime prev.agreed prev.proto.dropLast = some t0 →
          t0 ≤ (restoredRow row tws mask w).keep_alive_from.val)))
    (hlastsend : (∀ t0, ((txs prev.proto.dropLast).filter (!·.seg.data.isEmpty)).getLast?.map (·.t) =
        some t0 → (restoredRow row tws mask w).last_send.val = t0) ∧
      isRecoveryDeflation prev.agreed (entries prev.log.dropLast) = false) :
    EndNextStep mem laws config key s s' cs l now at_ row (restoredRow row tws mask w) (pre ++ [prev])
      inc x m (resumedNext prev inc) := by
  set nm := slotRecordId at_ row with hnm_def
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hcs' : cs nm = (pre ++ [prev]) ++ [inc] := by rw [hcs_nm]; simp
  have hrec := hR.1 nm hm.in_names
  rw [hcs'] at hrec
  -- The TIME-WAIT log ended with the SYN that reopened it.
  have hlk : Linked none ((pre ++ [prev, inc]).map Inc.toConn) := by
    have := (hR.1 nm hm.in_names).2.1
    rw [hcs_nm] at this
    exact this
  have hfol : Follows ((pre.getLast?.map Inc.toConn).or none) prev.toConn inc.toConn :=
    linked_last_follows none pre prev inc hlk
  obtain ⟨y, _, my, hlast, _⟩ : ∃ y z my, prev.log.getLast? = some (.entry (.received y my)) ∧
      inc.carried = [.entry (.received z my)] := by
    have h3 := hfol.2.2
    rw [show inc.toConn.start = .reopened from hreop] at h3
    exact h3
  have hsv' := hsv
  unfold SavedTw at hsv'
  dsimp only at hsv'
  obtain ⟨s1, _, s3, _, _, _, _, _, _, s10, _, _, _, s14, s15, _, _, s18, _, _, _, _, s23, s24, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s77, _⟩ := hsv'
  obtain ⟨at', hfin, _, hat_lt⟩ := s15
  obtain ⟨net, hnet, hetu⟩ := s10
  have hnet_inc : network inc.pair = some net := by rw [← s1]; exact hnet
  have hP : (resumedNext prev inc).proto = prev.proto.dropLast := resumedNext_proto prev inc y my hlast
  have hA : (resumedNext prev inc).agreed = prev.agreed := rfl
  have hJ : proj (entries prev.log.dropLast) = prev.proto.dropLast :=
    proj_entries_dropLast_rx prev.log y my hlast
  have hnames : nm ∈ names (toHostLog (l ++ [endEv nm inc.pair x m])) := by
    rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
    exact List.mem_append_left _ hm.in_names
  have hr1 : row.retrans.r1_ms.val = 3000 := by rw [(hRows.retrans_limits_wf at_ row hslot).1]; rfl
  have hm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [endEv nm inc.pair x m]) nm
      (restoredRow row tws mask w) (resumedNext prev inc) :=
    restoredRow_match tws mask w hsv hm hst hr1 y my hlast hnames hphase hsynAcked howedR hsent hmss
      (fun h => (hsyns h).1) hkarn hunack halive hlastsend
  obtain ⟨hrt, hpe, hid, hutR, htwe, hidle, hwake⟩ := restoredRow_timers tws mask w hsv y my hlast hw hkao
  obtain ⟨dOwed, dAck, dRto, dFin⟩ := restoredRow_due (s' := s')
    (l := l ++ [endEv nm inc.pair x m]) (nm := nm) tws mask w hsv y my hlast howedR hnoack
  have hro : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [prev, inc]) := by
    have := (hR.1 nm hm.in_names).2.2.2.1
    rw [hcs_nm] at this
    exact this
  have hv' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (inc.proto ++ [.received x]) := by
    obtain ⟨net1, hnet1, htr1, _⟩ := hinc1_closed
    rw [hnet_inc] at hnet1; obtain rfl := Option.some.inj hnet1
    have h := htr1.2.2.2.2.1
    rwa [show proj (entries (endInc inc x m).log) = inc.proto ++ [.received x] from
      (proto_snoc_rx inc.toConn x m)] at h
  have hvold : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 prev.agreed
      prev.proto.dropLast := by
    have h := hetu.2.2.2.2.1
    rwa [hJ] at h
  obtain ⟨rNC, rNS, rNL, rTW, rDef, rSyn, rPre, rSmb, rLen⟩ :=
    restoredRow_rows (s' := s') tws mask w hsv hmask
  refine
    { slot := hslot,
      syn_recv := hst,
      cs_nm := hcs',
      match0 := hm,
      act := hact,
      xt := hxt,
      fits := hfits,
      dispatch := hdispatch,
      inc1_ok := hinc1_ok,
      inc1_closed := hinc1_closed,
      inc1_syns_ws := hinc1_syns,
      d_own := rfl,
      d_pair := rfl,
      d_not_ended := resumedNext_not_ended prev inc y my hlast s3,
      follows := by
        have hgl : (pre ++ [prev]).getLast? = some prev := List.getLast?_concat
        rw [hgl]
        exact follows_resumedNext prev inc x m hact hreop,
      d_ok := incOk_resumedNext (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig net
        prev inc hnet_inc hetu,
      reopens := restore_reopens net hro hreop hnres hact hnet hv' hvold,
      d_clean := ?_,
      d_syns_ws := by rw [hP]; exact hsyns,
      clk := hclk',
      owed := howed,
      owed_start := hstart,
      owed_len := hlen,
      key_eq := hkey,
      turn := hturn,
      reports_owed := hrep,
      advice_owed := hadv,
      deferred_mask := hdm,
      deferred_at := hda,
      count := hcnt,
      other := hother,
      at_row := hat,
      not_closed := rNC,
      not_syn_sent := rNS,
      generation := rfl,
      reset := rfl,
      reports_kept := ⟨rfl, rfl, rfl⟩,
      negative_advice := rfl,
      cold := hcold,
      now_le := by
        rw [restoredRow_now]
        exact Nat.le_trans (hclk.row_now_le at_ row hslot) (by rw [hclk']; omega),
      deferred_bit := rDef,
      rx_storage := rfl,
      rtt_config := rfl,
      from_tw := rfl,
      ends_eq := fun _ => rfl,
      retrans_wf := ⟨(hRows.retrans_limits_wf at_ row hslot).1,
        (hRows.retrans_limits_wf at_ row hslot).2.1, s77⟩,
      syn_una_iss := fun _ => rSyn,
      ts_offset := fun _ => hts,
      receive_shift := fun _ => hrsh,
      pre_sync := rPre,
      send_max_le_buf := fun _ => rSmb,
      slot_wf := restoredRow_slotWf tws mask w hsv hst (slotWf_of_rowsInv hRows hslot) hm' hshifts
        hka hut hsack,
      unique_listen := fun h => absurd h rNL,
      rto_floor := fun h => absurd hrt h,
      persist_floor := fun h => absurd hpe h,
      time_wait_exact := fun _ => htwe,
      time_wait_only := fun h => (rTW h).elim,
      user_timeout_valid := fun h => absurd hutR h,
      idle_positive := fun h => absurd hid h,
      idle_exact := hidle,
      wake_eq := hwake,
      owed_ready := dOwed,
      ack_armed := dAck,
      rto_armed := dRto,
      zwp_armed := fun _ _ h => absurd h rLen,
      fin_progress := dFin,
      unsent_progress := fun _ h => absurd h rLen }
  all_goals exact test_hole

theorem endNextStep_restore {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {at_ : Usize} {row : conn.Conn Bf Rn}
    {pre : List (Inc Msg)} {prev inc : Inc Msg} {x : Rx} {m : RecvMore}
    (tws : conn.TimeWaitSaved) (mask : U8) (w : U64)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hclk : ClockInv mem laws config.receive_bytes key s l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = pre ++ [prev, inc])
    (hreop : inc.start = .reopened)
    (hsv : SavedTw laws config key row inc prev)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hinc1_ok : (endInc inc x m).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig)
    (hinc1_closed : ∃ net, network inc.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries (endInc inc x m).log) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries (endInc inc x m).log) inc.start.isReopened)
    (hinc1_syns : TcpProtoSpec.crossingSyns (endInc inc x m).proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hclk' : s'.clock.val = max now.val s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some (restoredRow row tws mask w)))
    -- `restore_time_wait_spec`.
    (hw : w.val = row.reopen.saved.time_wait_at.val)
    (hmask : (mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    -- Facts the invariant does not keep yet (board, Worker 2, 18:05 and 18:27).
    (hnres : inc.start.isResumed = false)
    (hts : let net := match row.ends.network with
        | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
        | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
      row.reopen.saved.send_cold.ts_offset.val =
        (tcpTsOffset key net (UInt16.ofNat row.ends.local_port.val)
          (UInt16.ofNat row.ends.remote_port.val)) % 4294967296)
    (hrsh : row.reopen.saved.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val)
    (hshifts : row.reopen.saved.agreed.send_shift.val ≤ 14 ∧ row.reopen.saved.agreed.receive_shift.val ≤ 14)
    (hka : row.reopen.saved.keep_alive_ms = seq.FAR ∨
      (1 ≤ row.reopen.saved.keep_alive_ms.val ∧ row.reopen.saved.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut : row.reopen.saved.user_timeout_ms = seq.FAR ∨
      (1 ≤ row.reopen.saved.user_timeout_ms.val ∧ row.reopen.saved.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hphase : phase prev.agreed prev.proto.dropLast = .synchronized)
    (hsynAcked : (sndState prev.agreed prev.proto.dropLast).synAcked = true)
    (howedR : owedReplies prev.agreed prev.proto.dropLast = [])
    (hnoack : ∀ idx rx, prev.proto.dropLast[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck prev.agreed (prev.proto.dropLast.take idx) rx = true →
      ∃ k tx, idx < k ∧ prev.proto.dropLast[k]? = some (.sent tx) ∧
        TcpProtoSpec.acksRx prev.agreed (prev.proto.dropLast.take idx) rx tx = true)
    (hsent : ∀ t, row.now.val ≤ t →
      bytesSent prev.proto.dropLast t = bytesSent prev.proto.dropLast row.now.val)
    (hmss : row.reopen.saved.agreed.receive_mss.val + 20 ≤ 1480)
    (hsyns : TcpProtoSpec.crossingSyns prev.proto.dropLast = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns prev.proto.dropLast, ∀ s2 ∈ TcpProtoSpec.ourSyns prev.proto.dropLast,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns prev.proto.dropLast, ∀ s2 ∈ TcpProtoSpec.peerSyns prev.proto.dropLast,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    -- Facts of the row `restore_time_wait` does not set yet (board, Worker 2, 18:05 and 18:27).
    (hcold : ColdMaskSound (restoredRow row tws mask w))
    (hkarn : row.karn.active = false)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) (restoredRow row tws mask w))
    (hkao : row.keep_alive_owed = conn.KeepAlive.No)
    (hunack : row.recv.unacknowledged.val ≤ (ackAllowance prev.agreed prev.proto.dropLast).1 ∧
      ((ackAllowance prev.agreed prev.proto.dropLast).2 = true → row.recv.unacknowledged = 0#u8))
    (halive : (restoredRow row tws mask w).probes_unanswered.val ≤
        keepAlivesUnanswered prev.agreed prev.proto.dropLast ∧
      ((restoredRow row tws mask w).idle = conn.Idle.On →
        (∀ r ∈ (rxs prev.proto.dropLast).filter (fun r => r.d.action == .process),
          r.t ≤ (restoredRow row tws mask w).last_heard.val) ∧
        (∀ r ∈ (rxs prev.proto.dropLast).filter (fun r => r.d.action == .process),
          r.t ≤ (restoredRow row tws mask w).keep_alive_from.val) ∧
        (∀ t0, lastKeepAliveTime prev.agreed prev.proto.dropLast = some t0 →
          t0 ≤ (restoredRow row tws mask w).keep_alive_from.val)))
    (hlastsend : (∀ t0, ((txs prev.proto.dropLast).filter (!·.seg.data.isEmpty)).getLast?.map (·.t) =
        some t0 → (restoredRow row tws mask w).last_send.val = t0) ∧
      isRecoveryDeflation prev.agreed (entries prev.log.dropLast) = false) :
    EndNextStep mem laws config key s s' cs l now at_ row (restoredRow row tws mask w) (pre ++ [prev])
      inc x m (resumedNext prev inc) := by
  set nm := slotRecordId at_ row with hnm_def
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hcs' : cs nm = (pre ++ [prev]) ++ [inc] := by rw [hcs_nm]; simp
  have hrec := hR.1 nm hm.in_names
  rw [hcs'] at hrec
  -- The TIME-WAIT log ended with the SYN that reopened it.
  have hlk : Linked none ((pre ++ [prev, inc]).map Inc.toConn) := by
    have := (hR.1 nm hm.in_names).2.1
    rw [hcs_nm] at this
    exact this
  have hfol : Follows ((pre.getLast?.map Inc.toConn).or none) prev.toConn inc.toConn :=
    linked_last_follows none pre prev inc hlk
  obtain ⟨y, _, my, hlast, _⟩ : ∃ y z my, prev.log.getLast? = some (.entry (.received y my)) ∧
      inc.carried = [.entry (.received z my)] := by
    have h3 := hfol.2.2
    rw [show inc.toConn.start = .reopened from hreop] at h3
    exact h3
  have hsv' := hsv
  unfold SavedTw at hsv'
  dsimp only at hsv'
  obtain ⟨s1, _, s3, _, _, _, _, _, _, s10, _, _, _, s14, s15, _, _, s18, _, _, _, _, s23, s24, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s77, _⟩ := hsv'
  obtain ⟨at', hfin, _, hat_lt⟩ := s15
  obtain ⟨net, hnet, hetu⟩ := s10
  have hnet_inc : network inc.pair = some net := by rw [← s1]; exact hnet
  have hP : (resumedNext prev inc).proto = prev.proto.dropLast := resumedNext_proto prev inc y my hlast
  have hA : (resumedNext prev inc).agreed = prev.agreed := rfl
  have hJ : proj (entries prev.log.dropLast) = prev.proto.dropLast :=
    proj_entries_dropLast_rx prev.log y my hlast
  have hnames : nm ∈ names (toHostLog (l ++ [endEv nm inc.pair x m])) := by
    rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
    exact List.mem_append_left _ hm.in_names
  have hr1 : row.retrans.r1_ms.val = 3000 := by rw [(hRows.retrans_limits_wf at_ row hslot).1]; rfl
  have hm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [endEv nm inc.pair x m]) nm
      (restoredRow row tws mask w) (resumedNext prev inc) :=
    restoredRow_match tws mask w hsv hm hst hr1 y my hlast hnames hphase hsynAcked howedR hsent hmss
      (fun h => (hsyns h).1) hkarn hunack halive hlastsend
  obtain ⟨hrt, hpe, hid, hutR, htwe, hidle, hwake⟩ := restoredRow_timers tws mask w hsv y my hlast hw hkao
  obtain ⟨dOwed, dAck, dRto, dFin⟩ := restoredRow_due (s' := s')
    (l := l ++ [endEv nm inc.pair x m]) (nm := nm) tws mask w hsv y my hlast howedR hnoack
  have hro : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [prev, inc]) := by
    have := (hR.1 nm hm.in_names).2.2.2.1
    rw [hcs_nm] at this
    exact this
  have hv' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (inc.proto ++ [.received x]) := by
    obtain ⟨net1, hnet1, htr1, _⟩ := hinc1_closed
    rw [hnet_inc] at hnet1; obtain rfl := Option.some.inj hnet1
    have h := htr1.2.2.2.2.1
    rwa [show proj (entries (endInc inc x m).log) = inc.proto ++ [.received x] from
      (proto_snoc_rx inc.toConn x m)] at h
  have hvold : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 prev.agreed
      prev.proto.dropLast := by
    have h := hetu.2.2.2.2.1
    rwa [hJ] at h
  obtain ⟨rNC, rNS, rNL, rTW, rDef, rSyn, rPre, rSmb, rLen⟩ :=
    restoredRow_rows (s' := s') tws mask w hsv hmask
  refine
    { slot := hslot, syn_recv := hst, cs_nm := hcs', match0 := hm, act := hact, xt := hxt,
      fits := hfits, dispatch := hdispatch, inc1_ok := hinc1_ok,
      inc1_closed := hinc1_closed, inc1_syns_ws := hinc1_syns,
      d_own := rfl, d_pair := rfl,
      d_not_ended := resumedNext_not_ended prev inc y my hlast s3,
      follows := by
        have hgl : (pre ++ [prev]).getLast? = some prev := List.getLast?_concat
        rw [hgl]
        exact follows_resumedNext prev inc x m hact hreop,
      d_ok := incOk_resumedNext (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig net
        prev inc hnet_inc hetu,
      reopens := restore_reopens net hro hreop hnres hact hnet hv' hvold, d_clean := ?_, d_syns_ws := by rw [hP]; exact hsyns,
      clk := hclk', owed := howed, owed_start := hstart, owed_len := hlen, key_eq := hkey,
      turn := hturn, reports_owed := hrep, advice_owed := hadv, deferred_mask := hdm,
      deferred_at := hda, count := hcnt, other := hother, at_row := hat,
      not_closed := rNC, not_syn_sent := rNS,
      generation := rfl, reset := rfl, reports_kept := ⟨rfl, rfl, rfl⟩, negative_advice := rfl,
      cold := hcold,
      now_le := by
        rw [restoredRow_now]
        exact Nat.le_trans (hclk.row_now_le at_ row hslot) (by rw [hclk']; omega),
      deferred_bit := rDef,
      rx_storage := rfl, rtt_config := rfl, from_tw := rfl, ends_eq := fun _ => rfl,
      retrans_wf := ⟨(hRows.retrans_limits_wf at_ row hslot).1,
        (hRows.retrans_limits_wf at_ row hslot).2.1, s77⟩,
      syn_una_iss := fun _ => rSyn,
      ts_offset := fun _ => hts, receive_shift := fun _ => hrsh,
      pre_sync := rPre, send_max_le_buf := fun _ => rSmb,
      slot_wf := restoredRow_slotWf tws mask w hsv hst (slotWf_of_rowsInv hRows hslot) hm' hshifts
        hka hut hsack,
      unique_listen := fun h => absurd h rNL,
      rto_floor := fun h => absurd hrt h, persist_floor := fun h => absurd hpe h,
      time_wait_exact := fun _ => htwe,
      time_wait_only := fun h => (rTW h).elim,
      user_timeout_valid := fun h => absurd hutR h, idle_positive := fun h => absurd hid h,
      idle_exact := hidle,
      wake_eq := hwake,
      owed_ready := dOwed, ack_armed := dAck, rto_armed := dRto,
      zwp_armed := fun _ _ h => absurd h rLen,
      fin_progress := dFin,
      unsent_progress := fun _ h => absurd h rLen }
  · -- d_clean
    intro z mz hcar
    exfalso
    have h14 := s14
    have hc : entries prev.log.dropLast = [.received z mz] := by
      have : (resumedNext prev inc).carried = prev.log.dropLast := rfl
      rw [← this, hcar]; rfl
    rw [hc] at h14
    simp [Entry.closeCall] at h14

end TcpLayerTopHandshakeSynRecvEndNextRestoreSlot
