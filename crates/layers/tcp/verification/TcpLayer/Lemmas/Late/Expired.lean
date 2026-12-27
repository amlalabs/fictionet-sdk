import TcpLayer.Lemmas.Late.Resend
import TcpLayer.Lemmas.Late.SameRetries
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.SynUnacked.FirstSynAckOwed
import TcpLayer.Lemmas.Stream.R2Reached
import TcpLayer.Lemmas.Timers.Plan.AnsweredOfPlan
import TcpLayer.Top.Wake.StoppedByR2

/-! # The wake comes at once when the retransmission timer expired and no segment answered

"Send the segment at the front of the retransmission queue again" (RFC 9293 3.10.8). A row with such an expiry owes the
segment, unless R2 stopped it (`owes_or_stopped`). Under every reading of the log that takes the host's Window Scale. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerTopTimersTickSlot TcpTop

set_option autoImplicit false

namespace TcpLayerLate

/-- R2 stopped the segment in one log when it did in the other. -/
theorem stopped_alike {Message : Type} {a₁ a₂ : Agreed} {front₁ front₂ tail : List (Entry Message)}
    (quiet : Uniq.Front front₂)
    (along : ∀ n, SameProto a₁ a₂ (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
      SameView a₁ a₂ (front₁ ++ tail.take n) (front₂ ++ tail.take n))
    (events : proj (front₁ ++ tail) = proj (front₂ ++ tail))
    (set : settingsNow tcpEndpointConfig (front₁ ++ tail) = settingsNow tcpEndpointConfig (front₂ ++ tail))
    (timed : ∀ r2, r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig (front₁ ++ tail)) = some r2 →
      ∃ n ms, r2 = .timeoutsAndElapsed n ms)
    {y : UInt32} {t : Nat} (stopped : StoppedByR2 a₁ (front₁ ++ tail) y t) :
    StoppedByR2 a₂ (front₂ ++ tail) y t := by
  obtain ⟨out, unanswered, notFirst, ⟨r2, limit, hit⟩, none_⟩ := stopped
  obtain ⟨proto, view⟩ := along tail.length
  rw [List.take_length] at proto view
  have same : phase a₁ (proj (front₁ ++ tail)) = phase a₂ (proj (front₂ ++ tail)) := by
    have up := proto.established
    rw [events] at up ⊢
    unfold phase
    rw [up]
  have form : ∃ n ms, r2 = .timeoutsAndElapsed n ms := by
    unfold thresholds at limit
    dsimp only at limit
    split at limit
    · exact ⟨_, _, (Option.some.inj limit).symm⟩
    · exact timed r2 limit
  obtain ⟨n, ms, rfl⟩ := form
  exact ⟨(proto.out y).symm.trans out, proto.answered.symm.trans unanswered, by rwa [← same, ← proto.core.1, ← events],
    ⟨_, (congrArg Prod.snd (thresholds_alike proto view set y)).symm.trans limit,
      (reached_alike proto view y t n ms).symm.trans hit⟩,
    noPending_alike quiet along set timed none_⟩

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {own cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {w clock : U64} {ro ao : Bool} {t : Nat}

/-- A row with an expiry no segment answered owes a segment, or R2 stopped the one at SND.UNA. -/
theorem owes_or_stopped
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotInv laws config key cookieKey deviceMtu own l clock ro ao i row)
    (active : ActiveAt deviceMtu laws own l i row inc) (four : HasFourTuple row.state)
    (recovery : TcpLayerTopRowRecovery.RowRecovery row inc) (held : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (times : ∀ e ∈ entries inc.log, e.time ≤ clock.val) (later : clock.val ≤ t)
    (late : ¬ RetransmittedOnExpiry inc.agreed (entries inc.log)) {y : UInt32}
    (waits : earliestRtoPosition inc.agreed (entries inc.log) = some y) :
    OwesNow mem row ∨ StoppedByR2 inc.agreed (entries inc.log) y t := by
  have kept := slot.resend_kept inc active
  have back := kept.back.resolve_left late
  have matched := active.2.2
  have wf := slot.slot_wf.connected four
  have owes (ready : RowReadyOrDeferred row) : OwesNow mem row := ready.imp_left fun ready =>
    ⟨fun p plan none_ => late (TcpLayerTopTimersPlan.answered_of_plan reads slot active
      (fun _ => ⟨inc, recovery, held⟩) plan (by rintro ⟨_, is_⟩; rw [none_] at is_; cases is_)), ready⟩
  rcases kept.expiry late with ready | blocked
  · exact .inl (owes ready)
  obtain ⟨position, -⟩ := recovery.retrans_origin_sync four back.out
  obtain rfl := Option.some.inj (waits.symm.trans position)
  obtain ⟨reached_, unanswered⟩ := TcpLayerTopStreamR2.r2_reached_of_blocked blocked matched recovery four wf.iss_le_una
    back.out slot.retrans_limits_wf times later
  have sent : row.send.iss.val < row.send.max.val := lt_of_le_of_lt wf.iss_le_una back.out
  obtain ⟨iss, una, nxt, -⟩ := matched.snd_sync four sent
  by_cases first : phase inc.agreed inc.proto = .synReceived ∧ (ourSyns inc.proto).any (·.isSynAck) = false
  · -- The log owes the first SYN,ACK, which R2 does not hold back.
    obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? active.2.1)
    have owed := TcpLayerTopRowSynUnacked.first_synAck_owed trace.events_ok matched.not_ended matched.not_awaiting_rst
      matched.not_pending_abort first.1 first.2
    refine .inl (owes ((slot.owed_conn_replies inc active (List.ne_nil_of_mem owed)).resolve_right fun holds => ?_))
    obtain ⟨-, state, start, -, -, gone, -⟩ := holds
    have mark := (held.first_syn_ack four).1 (.inl state) start sent
    rw [first.2, gone] at mark
    cases mark
  · obtain ⟨-, -, -, -, -, none_, -⟩ := matched.no_pending_obl
    exact .inr ⟨TcpLayerTopFrame.outstanding_una_of _ _ _ (Option.isSome_iff_exists.mpr ⟨_, iss⟩) una nxt back.out
      (by have := wf.send_room; omega), unanswered, fun both => first ⟨both.1, both.2.2⟩, reached_, none_⟩

/-- With an expiry no segment answered the wake is at once, unless R2 stopped the segment that waits or the layer below
put the connection off. -/
theorem wake_at_expiry (inv : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (late : ¬ RetransmittedOnExpiry inc.agreed (entries inc.log)) {y : UInt32}
    (waits : earliestRtoPosition inc.agreed (entries inc.log) = some y)
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) (later : s.clock.val ≤ t) :
    w.val = 0 ∨ TcpTop.PutOff mem s nm ∨ StoppedByR2 inc.agreed (entries inc.log) y t := by
  have rel := inv.toRel
  obtain ⟨own, reads₀, rows, notBefore, due⟩ := inv.witness
  have tcb := holds_of_waits rel reads₀ rows.rows reads named member live waits
  obtain ⟨at_, row, inc₀, active, rfl, four, tcb₀, same, scale, -⟩ :=
    row_same_events rel reads₀ rows.rows reads named member live tcb first took
  obtain ⟨front₁, front₂, tail, log₁, log₂, one, two, along⟩ :=
    log_alike_of_row rel reads₀ rows.rows reads named member live tcb active rfl tcb₀ same scale
  by_cases putOff : RowPutOff s row
  · exact .inr (.inl ⟨putOff.2, at_, row, active.1, rfl, active.2.1, putOff.1⟩)
  have whole := along tail.length
  rw [List.take_length, ← log₁, ← log₂] at whole
  have events : proj (front₁ ++ tail) = proj (front₂ ++ tail) := log₁ ▸ log₂ ▸ same
  rcases owes_or_stopped reads₀ (slotInv_of_invs rel.clock_inv rel.host_queue rows.rows notBefore due active.1)
      active.2 four (rows.recovery active.1 active.2.2.1) (rows.reads active.1 active.2.2.1)
      (TcpLayerTopRecoverable.entries_time_le_of_hostReads reads₀ rel.clock_inv.host_time_le named inc₀
        (List.mem_of_getLast? active.2.2.1)) later
      (fun answered => late (log₂ ▸ answered_alike two (fun n => (along n).1) events (log₁ ▸ answered)))
      ((whole.2.position whole.1).trans waits) with owes | stopped
  · exact .inl (((wake_row rows.rows rel.host_queue active.1 active.2.1 run).1 putOff).2 owes)
  · have last := TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 _ named).2.1 member live
    have set := (Uniq.settingsNow_of_held reads₀ named (rel.opened.first _) active.2.2.1
        (.inl (by rwa [Uniq.recordAt_tcbs (reads₀.1 _ named) active.2.2.1]))).trans
      (Uniq.settingsNow_of_held reads named (rel.opened.first _) last
        (.inl (by rwa [Uniq.recordAt_tcbs (reads.1 _ named) last]))).symm
    have r2 := active.2.2.2.settings_sync.2.2.1
    rw [log₁, log₂] at set
    rw [log₁] at stopped r2
    rw [log₂]
    refine .inr (.inr (stopped_alike two along events set (fun r2' is_ => ?_) stopped))
    rw [r2] at is_
    split at is_
    · cases is_
    · exact ⟨_, _, (Option.some.inj is_).symm⟩

end TcpLayerLate
