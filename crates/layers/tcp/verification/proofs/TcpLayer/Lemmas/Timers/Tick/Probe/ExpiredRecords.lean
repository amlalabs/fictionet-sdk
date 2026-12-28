import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredSlot

/-! # A row's records across a timeout of the probes' timer

`lastRecords_probed`: a row that probes the peer's closed window keeps its records
(`LastRecords`) when it counts the timeout and owes a probe (`probedRow`). Nothing is
outstanding, and while the layer below has put something off the timeout is not counted. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpEffect (timedOut)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickProbe

section
variable {Bf Rn : Type}

variable {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

theorem rowRecords_probed {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {now wake : U64} (old : RowRecords deviceMtu lwE row inc)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state)
    (notSyn : row.state ≠ .SynSent ∧ row.state ≠ .SynReceived)
    (empty : row.send.una = row.send.max) (hasSent : row.send.iss.val < row.send.max.val) :
    RowRecords deviceMtu lwE (probedRow row now wake)
      (Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)) := by
  have log : entries (Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)).log =
      entries inc.log ++ rowProbeEntries row now := by
    rw [appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have entry : ∀ e ∈ rowProbeEntries row now, ProbeEntry e := fun e => probeEntry_of_mem
  have proto : (Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)).proto = inc.proto := by
    show proj (entries (Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)).log) = _
    rw [log]
    exact proj_append_timerOnly _ _ fun e member => timerOnly_of_mem member
  have quiet : ∀ e ∈ rowProbeEntries row now, TcpLayerTopRowRecovery.Quiet e := fun e member => by
    obtain ⟨t, rfl | rfl | rfl⟩ := entry e member <;>
      exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  have started : phase inc.agreed inc.proto ≠ .start := by
    rw [matched.phase_eq]
    cases state : row.state <;> simp [rowPhase, state, hasSent, HasFourTuple] at four ⊢
  have some_ : (rowProbeEntries row now : List (Entry Msg)) ≠ [] := by
    simp [rowProbeEntries, expiryEntries]
  have rto := (probeEntries_kept (deviceMtu := deviceMtu) nm inc.pair (rowProbeEntries row now)
    l inc entry started .rto (by decide) some_).1
  have none_ : ¬ row.send.una.val < row.send.max.val := by
    rw [empty]; exact Nat.lt_irrefl _
  have owed : row.ack_owed = true → (probedRow row now wake).ack_owed = true := by
    intro before
    change (row.timers.ack != seq.FAR || row.ack_owed) = true
    rw [before, Bool.or_true]
  have unsampled : ∀ e ∈ (rowProbeEntries row now).takeWhile Entry.isReaction, e.isRtt = false :=
    TcpLayerTopRowRecovery.noSample_of_all fun e member => by
      obtain ⟨t, rfl | rfl | rfl⟩ := entry e member <;> rfl
  have noArrival : ∀ y m, .received y m ∉ rowProbeEntries row now := fun y m member => by
    obtain ⟨t, no | no | no⟩ := entry _ member <;> cases no
  refine rowRecords_of_append_finAckOwed (es := rowProbeEntries row now)
    (timerStart := fun start => start.of_append rfl log unsampled id rfl rfl rfl rfl rfl rfl (.of_quiet noArrival)
      fun e member _ => by obtain ⟨_, rfl | rfl | rfl⟩ := entry e member <;> nofun)
    (holdStart := fun start => start.of_append rfl log (·.quiet noArrival)
      (fun e member => by obtain ⟨t, rfl | rfl | rfl⟩ := entry e member <;> rfl) unsampled id ⟨rfl, rfl⟩
      (fun idle => ⟨idle, fun _ => rfl⟩) fun _ put => ⟨put, rfl⟩)
    (advisedKept := fun run told on => ?_)
    (synTimers := fun _ => TcpLayerTopRowReads.synTimersQuiet_of_state notSyn)
    (limitedEq := fun bit => by
      change ((timedOut row).cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0
      rwa [TcpEffect.timedOut_bit row _ (by rewrite [conn.COLD_RX_eq, conn.COLD_LIMITED_eq]; decide)])
    (iwRow := fun count => count.of_same id rfl rfl rfl rfl rfl
      (TcpEffect.timedOut_bit row _ (by rewrite [conn.COLD_RX_eq, conn.COLD_IW_eq]; decide))
      rfl rfl rfl rfl (TcpLayerTopRowIwCount.IwLogKept.rfl _))
    old rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl, fun run => run.elim (fun lt => absurd lt none_) fun held =>
      congrArg (·.incarnation.retrans.retransmissions) (TcpEffect.timedOut_put_off held)⟩
    (SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl (Nat.le_refl _) rfl
    (fun syn => absurd syn notSyn.1) rfl rfl (by rw [proto]; rfl)
    (fun _ => TcpLayerTopRowReads.crossingTaken_of_not_synRecv notSyn.2)
    (fun _ => TcpLayerTopRowReads.crossingAwaited_of_not_synRecv notSyn.2)
    (fun before => TcpLayerTopRowRecovery.karnUnsampled_frame before id rfl (fun act => ⟨act, rfl⟩)
      (Nat.le_refl _) (Nat.le_refl _) rfl log
      (fun e member s n => (quiet e member).not_sent s n)
      (flag := (TcpLayerCookie.any_isRebuilt_append (by simp [Ev.isRebuilt])).symm))
    (fun before => TcpLayerTopRowRecovery.rtoEst_of_same before id rfl
      (congrArg (·.estimate) rto))
    rfl rfl rfl log quiet
    (fun e member t n => by obtain ⟨t, rfl | rfl | rfl⟩ := entry e member <;> exact ⟨nofun, nofun⟩)
    (fun mark => by rw [proto]; exact mark) rfl rfl rfl rfl
    (fun fin tuple notTw peerFin running => absurd rfl running) rfl rfl rfl rfl
    (fun text => TcpLayerTopRowReads.closingNoText_of_same text rfl rfl rfl rfl)
    (fun origin => origin.append_quiet rfl rfl rfl rfl rfl rfl rfl log quiet)
    (fun far => far.of_same id rfl rfl rfl rfl rfl)
    (fun ack => TcpLayerTopRowReads.synAckAck_of_step ack rfl
      (fun member => by rw [proto] at member; exact member) rfl rfl owed rfl rfl
      (fun received => absurd received notSyn.2))
    (fun seat => TcpLayerTopRowReads.seatReads_of_same seat rfl rfl rfl rfl rfl rfl id
      (fun syn => (syn.elim notSyn.1 notSyn.2).elim))
    (fun armed => TcpLayerTopRowReads.rtoArmed_of_same armed rfl rfl rfl rfl rfl rfl (Nat.le_refl _))
    id rfl rfl
  rcases run with lt | held
  · exact absurd lt none_
  · refine ⟨?_, on⟩
    change (timedOut row).retrans.r1_advised = true at told
    rwa [TcpEffect.timedOut_put_off (row := row) held] at told

/-- **A row's records across a timeout of the probes' timer.** -/
theorem lastRecords_probed {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {pre : List (Inc Msg)} {inc : Inc Msg} {now wake : U64}
    (old : LastRecords deviceMtu lwE row (pre ++ [inc]))
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state)
    (notSyn : row.state ≠ .SynSent ∧ row.state ≠ .SynReceived)
    (empty : row.send.una = row.send.max) (hasSent : row.send.iss.val < row.send.max.val) :
    LastRecords deviceMtu lwE (probedRow row now wake)
      (pre ++ [Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)]) := by
  have log : entries (Inc.appendOwn inc ((rowProbeEntries row now).map Ev.entry)).log =
      entries inc.log ++ rowProbeEntries row now := by
    rw [appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  refine old.of_snoc
    (fun records => rowRecords_probed records matched four notSyn empty hasSent)
    (fun armed released waiting =>
      TcpLayerTopTimersTickCloseRow.OrphanDeadlineMatches.append_quiet (armed released waiting)
        log rfl rfl ?_ rfl rfl)
    (fun retry => TcpLayerPathRetry.RowRetry.snoc fun tuple => ?_)
    (fun _ => .of_not_silent fun silent => by
      have unacked := (silent.of_extension log rfl (TcpLayerSynExpiry.activeOpen_frame log
        (by unfold rowProbeEntries probeEntries expiryEntries; split <;> split <;> rfl))).2.2
      have acked := (matched.snd_sync four hasSent).2.2.2.1
      have advanced : row.send.iss.val < row.send.una.val := by rwa [empty]
      exact Bool.noConfusion (unacked.symm.trans (acked.trans (decide_eq_true advanced))))
  · exact proj_append_timerOnly (M := Msg) [] (rowProbeEntries row now)
      fun e member => timerOnly_of_mem member
  · rw [log]
    refine (retry.last tuple).frame rfl rfl rfl rfl rfl fun e member => ?_
    obtain ⟨t, rfl | rfl | rfl⟩ := probeEntry_of_mem member <;> rfl

end

end TcpLayerTopTimersTickProbe
