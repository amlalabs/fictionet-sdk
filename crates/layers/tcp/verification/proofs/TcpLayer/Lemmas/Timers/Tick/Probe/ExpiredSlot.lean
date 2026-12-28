import TcpLayer.Inv.TopInv.RowDefs.ColdMask
import TcpLayer.Lemmas.Late.AnsweredKept
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredRow
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredWaits
import TcpLayer.Lemmas.Timers.Tick.Slot

/-! # The slot invariant across a timeout of the probes' timer

`slotInv_probed`: the slot whose row probes the peer's closed window keeps `SlotInv` when the
row counts the timeout and owes a probe (`probedRow`), given the row's match with the grown
log (`rowMatchesInc_probeEntries`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickCalmIdle
open TcpEffect (timedOut)
open TcpLayerRetransmitTimeout (advised coldMask firstR1 r1Reached r1Advised)

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem coldMaskSound_advised {row : conn.Conn Bf Rn} (sound : ColdMaskSound row) :
    ColdMaskSound (advised row) := by
  refine ⟨fun cold => ?_, fun cold => ?_⟩
  · change ((coldMask row).val &&& conn.COLD_TX.val) ≠ 0
    have marked := sound.1 cold
    unfold coldMask
    split
    · rw [UScalar.val_or, Nat.and_or_distrib_right]
      exact fun none_ => marked (Nat.or_eq_zero_iff.mp none_).1
    · exact marked
  · change ((coldMask row).val &&& conn.COLD_RX.val) ≠ 0
    cases first : firstR1 row with
    | true =>
      unfold coldMask
      rw [ite_eq_left first]
      change ((row.cold_mask.val ||| conn.COLD_RX.val) &&& conn.COLD_RX.val) ≠ 0
      rw [Nat.and_or_distrib_right, Nat.and_self]
      intro none_
      have rx : conn.COLD_RX.val = 2 := conn.COLD_RX_val
      have := (Nat.or_eq_zero_iff.mp none_).2
      omega
    | false =>
      have mask : coldMask row = row.incarnation.cold_mask := by
        unfold coldMask; rw [first]; rfl
      have same : r1Advised row = row.incarnation.retrans.r1_advised := by
        unfold firstR1 at first
        unfold r1Advised
        cases reached : r1Reached row <;> cases told : row.incarnation.retrans.r1_advised <;>
          simp [reached, told] at first ⊢
      rw [mask]
      refine sound.2 ?_
      change coldRx { row with incarnation.retrans.r1_advised := r1Advised row } = true at cold
      rw [same] at cold
      exact cold

theorem coldMaskSound_probed {row : conn.Conn Bf Rn} (now wake : U64) (sound : ColdMaskSound row) :
    ColdMaskSound (probedRow row now wake) := by
  have counted : ColdMaskSound (timedOut row) := by
    rcases TcpEffect.timedOut_eq row with same | same <;> rw [same]
    exacts [sound, coldMaskSound_advised sound]
  exact ⟨counted.1, counted.2⟩

theorem slotInv_probed {cs cs' : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)}
    {clk : U64} {ro ao ro' ao' : Bool} {i : Usize} {row : conn.Conn Bf Rn} {now wake : U64}
    {pre : List (Inc Msg)} {inc inc' : Inc Msg} {more : List (Entry Msg)}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (four : HasFourTuple row.state) (owes : row.owes = true) (clock : row.now = now)
    (probing : TcpEffect.probing row = true) (ended : row.timers.persist.val ≤ now.val)
    (first : row.retrans.probe_ms = 0#u64 → TcpEffect.probeDue row now = true)
    (settled : wake.val = min row.timers.retransmit.val
      (min seq.FAR.val (min row.timers.time_wait.val
        (min (TcpEffect.probeAgainAt row now).val row.timers.idle.val))))
    (reports : ro' = false → (probedRow row now wake).reports.pending = false)
    (advice : ao' = false → (probedRow row now wake).retrans.negative_advice_owed = false)
    (before : cs (slotRecordId i row) = pre ++ [inc])
    (after : cs' (slotRecordId i row) = pre ++ [inc'])
    (agreed : inc'.agreed = inc.agreed) (proto : inc'.proto = inc.proto)
    (log : entries inc'.log = entries inc.log ++ more) (segments : ∀ e ∈ more, NoSegment e)
    (dated : ∀ e ∈ more, e.time = now.val)
    (again : row.retrans.probe_ms ≠ 0#u64 → AgainBy inc.agreed (entries inc.log ++ more) (TcpEffect.probeAgainAt row now))
    (waits : windowWaits inc.agreed (entries inc.log) = true)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed (entries inc'.log)
      inc'.start.isReopened (inc'.own.any Ev.isRebuilt))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row)
      (probedRow row now wake) inc') :
    SlotInv laws config key cookieKey deviceMtu cs' (l ++ es) clk ro' ao' i
      (probedRow row now wake) := by
  subst clock
  have fields := TcpEffect.probing_iff.mp probing
  have quiet : row.send.max = row.send.una := fields.2.1
  have open_ : row.state ≠ .Closed := ne_closed_of_ft four
  have last : (cs (slotRecordId i row)).getLast? = some inc := by rw [before]; simp
  have active : ActiveAt deviceMtu laws cs l i row inc :=
    ⟨open_, last, rmi_last_of_slot slot open_ last⟩
  have last' : (cs' (slotRecordId i row)).getLast? = some inc' := by rw [after]; simp
  have only_ : ∀ found, ActiveAt deviceMtu laws cs' (l ++ es) i (probedRow row row.now wake) found →
      found = inc' := by
    rintro found ⟨_, isLast, _⟩
    exact Option.some.inj (isLast.symm.trans last')
  have none_ : ¬ row.send.una.val < row.send.max.val := by
    rw [quiet]; exact Nat.lt_irrefl _
  have ready : RowReadyOrDeferred (probedRow row row.now wake) := Or.inl owes
  have wf := slot.slot_wf.connected four
  exact
    { slot with
      row_fresh_isn := slot.row_fresh_isn.of_frame id rfl rfl rfl rfl rfl (Nat.le_refl _)
      reports_owed_sound := reports
      advice_owed_sound := advice
      cold_mask_sound := coldMaskSound_probed row.now wake slot.cold_mask_sound
      live_no_close_report := fun live => by
        change (timedOut row).reports.close = _
        rcases TcpEffect.timedOut_eq row with same | same <;> rw [same]
        · exact slot.live_no_close_report live
        · change (TcpLayerRetransmitTimeout.r1Reports row).close = _
          unfold TcpLayerRetransmitTimeout.r1Reports
          split <;> exact slot.live_no_close_report live
      slot_wf := slot.slot_wf.frame rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun closed => absurd closed open_)
        (fun listens => absurd listens (ne_listen_of_ft four))
        (fun _ => { wf with matched := ⟨inc', last', matched, wf.matched.choose_spec.2.2⟩ })
      reopen_saved_sync := fun _ _ => slot.reopen_saved_sync inc active
      rto_floor := fun _ _ => slot.rto_floor inc active
      persist_floor := fun _ _ _ => by
        refine ⟨row.now.val, le_rfl, ?_⟩
        change min (row.now.val + 1) seq.FAR.val ≤ (TcpEffect.probeAgainAt row row.now).val
        have rto := TcpEffect.rtoMs_val row
        have low := wf.rto_min
        change 1000 ≤ row.incarnation.rtt.rto.val at low
        have far := seq.FAR_val_max
        have top : 1 < seq.FAR.val := by rw [seq.FAR_val]; norm_num
        have sum := Library.u64_saturating_add_val row.now (TcpEffect.rtoMs row)
        unfold TcpEffect.probeAgainAt
        rw [sum, ← far, rto]
        clear rto sum far
        generalize seq.FAR.val = last_ at top ⊢
        generalize row.incarnation.rtt.rto.val = rto at low ⊢
        omega
      persist_at_una := fun _ _ _ => .inl ⟨quiet, (TcpEffect.probing_iff_waits.mp probing).2.2.2⟩
      time_wait_exact := fun found live => by
        obtain rfl := only_ found live
        rw [agreed, proto]
        exact slot.time_wait_exact inc active
      idle_deadlines_exact := by
        obtain ⟨idle, noKeep, off, on, due⟩ := slot.idle_deadlines_exact
        refine ⟨idle, noKeep, off, fun isOn => ?_,
          due.frame rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) (ready := fun _ _ => ready)⟩
        obtain ⟨keep, user⟩ := on isOn
        refine ⟨keep, ?_⟩
        have half : TcpEffect.halfOpenPassive row = false := by
          cases h : TcpEffect.halfOpenPassive row with
          | false => rfl
          | true =>
            have synced := ((TcpEffect.halfOpenPassive_iff row).mp h).1
            have same := (slot.syn_una_iss_sync four).1 (Or.inr synced)
            have past := fields.2.2.1
            rw [show row.incarnation.send.una = row.incarnation.send.iss from same] at past
            exact absurd past (Nat.lt_irrefl _)
        have still : TcpEffect.halfOpenPassive (probedRow row row.now wake) = false := half
        refine user.trans ?_
        simp only [userTimeoutDeadline, half, still, Bool.false_eq_true, ↓reduceIte]
        rfl
      timers_wake_eq := settled
      owed_conn_replies := fun _ _ _ => Or.inl ready
      active_open_syn_due := fun _ _ _ _ => Or.inl ready
      ack_deadline_armed := fun found idx rx live received needs unacked => by
        obtain rfl := only_ found live
        rw [proto] at received unacked
        rw [agreed, proto] at needs
        rw [agreed] at unacked
        obtain ⟨notClosed, notListen, notSyn, owed⟩ :=
          slot.ack_deadline_armed inc idx rx active received needs unacked
        refine ⟨notClosed, notListen, notSyn, Or.inl ⟨?_, owes⟩⟩
        change (row.incarnation.timers.ack != seq.FAR || row.incarnation.ack_owed) = true
        rw [Bool.or_eq_true]
        rcases owed with ⟨now_, _⟩ | ⟨now_, _⟩ | ⟨running, _⟩
        · exact Or.inr now_
        · exact Or.inr now_
        · exact Or.inl (bne_iff_ne.mpr running)
      unacked_rto_armed := fun found position live earliest => by
        obtain rfl := only_ found live
        rw [agreed, proto] at earliest
        exact absurd (slot.unacked_rto_armed inc position active earliest).1 none_
      unacked_retransmit_armed := fun _ _ out => absurd out none_
      window_waits := fun found live => by
        obtain rfl := only_ found live
        rw [agreed, log]
        exact windowWaits_probed (slot.window_waits inc active) waits owes ended first
          (fun opening => fields.2.2.1.ne' (congrArg UScalar.val ((slot.syn_una_iss_sync four).1 (.inl opening)))) segments
          (fun e inside => wf.una_since.trans_eq (dated e inside).symm) again
      fin_queued_progress := fun _ _ _ => Or.inl ready
      fin_queued_ready := fun _ _ _ _ _ _ => Or.inl ready
      text_kept := fun _ _ => .of_ready ready
      resend_kept := fun found live => by
        obtain rfl := only_ found live
        have idle : earliestOutstanding inc.agreed inc.proto = none :=
          Option.eq_none_iff_forall_ne_some.mpr fun at_ out => none_ (slot.unacked_rto_armed inc at_ active out).1
        exact .of_idle quiet.symm (TcpLayerLetGo.answered_of_idle (by rw [agreed, proto]; exact idle)) (slot.resend_kept inc active).stamps.come
      unsent_progress := fun _ _ _ _ _ _ => Or.inl ready
      pending_report_pullable := fun found live pending => by
        obtain rfl := only_ found live
        exact absurd obligations pending }

end TcpLayerTopTimersTickProbe
