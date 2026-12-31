import TcpLayer.Effect.Output.ProbeStep
import TcpLayer.Lemmas.Timers.Tick.Calm.Tail.SlotInvTickTail
import TcpLayer.Lemmas.Timers.Tick.Probe.ClosedRel
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredRel

/-! # The probe step of a tick, on the host

A tick is its main step and then, if the persist timer is due on a row that probes the peer's
closed window, the timeout of the probes' timer. `ProbeStep`: what that second step does to
the row `main` the main step left. `probeStep_of_tail` reads it off the tick's tail.
`rel_probe_step`: the host with `main` in the slot keeps `TcpTopRel` across the probe step. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTickRowForTake (raiseFlags)
open TcpLayerTopTimersTickCalmTail (slotInv_tick_tail rmi_tick_tail_of)
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickCloseRecords (ClosedRecords)
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickReads (csAppend)
open TcpLayerTopTimersTickSlot (slotInv_of_invs)
open TcpLayerRetransmitTimeout (r2Due since)

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

section
variable {Bf Rn : Type}

/-- The probe step from the row `main` of a tick's main step to the tick's row. `due`: the
persist timer has run out. -/
inductive ProbeStep (iR : core.convert.AsRef Bf (Slice U8)) (iM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (due : Prop) (main : conn.Conn Bf Rn) (now : U64) : conn.Conn Bf Rn → Prop
  /-- No probe is due: the main step's row stays. -/
  | none (quiet : due → TcpEffect.probing main = false) :
      ProbeStep iR iM eR eM due main now main
  /-- The first probe is not due yet: the persist timer runs on to its time. -/
  | early (reached : due) (probing : TcpEffect.probing main = true)
      (runs : main.timers.persist ≠ seq.FAR) (unprobed : main.retrans.probe_ms = 0#u64)
      (early : TcpEffect.probeDue main now = false) :
      ProbeStep iR iM eR eM due main now (TcpEffect.settledRow (TcpEffect.probeTimed main))
  /-- R2 is not reached and a probe is owed. -/
  | owed (reached : due) (probing : TcpEffect.probing main = true) (ended : main.timers.persist.val ≤ now.val)
      (first : main.retrans.probe_ms = 0#u64 → TcpEffect.probeDue main now = true)
      (below : main.retrans.first_handoff = .None → ∃ el, seq.sub0 now (since main) = ok el ∧ r2Due main el = false) :
      ProbeStep iR iM eR eM due main now
        (TcpEffect.settledRow (TcpEffect.probeOwed (TcpEffect.timedOut main) now))
  /-- The timeout reaches R2 and ends the row. -/
  | closed {el : U64} (reached : due) (probing : TcpEffect.probing main = true)
      (first : main.retrans.probe_ms = 0#u64 → TcpEffect.probeDue main now = true)
      (counts : main.retrans.first_handoff = .None)
      (elapsed : seq.sub0 now (since main) = ok el) (ends : r2Due main el = true) :
      ProbeStep iR iM eR eM due main now (probeClosed main)

/-- With the persist timer not due the probe step does nothing. -/
theorem ProbeStep.eq_main_of_not_due {iR : core.convert.AsRef Bf (Slice U8)}
    {iM : core.convert.AsMut Bf (Slice U8)} {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {due : Prop} {main after : conn.Conn Bf Rn}
    {now : U64} (step : ProbeStep iR iM eR eM due main now after) (off : ¬ due) : after = main := by
  cases step with
  | none _ => rfl
  | early reached | owed reached => exact absurd reached off
  | closed reached => exact absurd reached off

/-- On a row that does not probe the probe step does nothing. -/
theorem ProbeStep.eq_main_of_quiet {iR : core.convert.AsRef Bf (Slice U8)}
    {iM : core.convert.AsMut Bf (Slice U8)} {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {due : Prop} {main after : conn.Conn Bf Rn}
    {now : U64} (step : ProbeStep iR iM eR eM due main now after)
    (quiet : TcpEffect.probing main = false) : after = main := by
  cases step with
  | none _ => rfl
  | early _ probing | owed _ probing | closed _ probing => rw [quiet] at probing; cases probing

/-- The probe step read off a tick's tail. `acked` is the row the tail probes, `kept` the
main step's row: the same but for its timers. -/
theorem probeStep_of_tail {iR : core.convert.AsRef Bf (Slice U8)}
    {iM : core.convert.AsMut Bf (Slice U8)} {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {acked after : conn.Conn Bf Rn}
    {persist wake : U64} {now : U64} {due : Prop}
    (synUnread : due → acked.state = .SynSent ∨ acked.state = .SynReceived →
      acked.send.una.val ≤ acked.send.iss.val)
    (ended : due → acked.timers.persist.val ≤ now.val ∧ acked.timers.persist.val < seq.FAR.val)
    (persists : persist = seq.FAR ∧ TcpLayerNothingLeft.Stopped acked ∨ persist = acked.timers.persist) :
    let kept : conn.Conn Bf Rn := { acked with
      incarnation.timers := { acked.incarnation.timers with persist := persist, wake := wake } }
    ((due → TcpEffect.probing acked = false) → after = kept) →
    (due → TcpEffect.probing acked = true → TcpEffect.ProbingTail iR iM eR eM acked now after) →
    ProbeStep iR iM eR eM due kept now after := by
  intro kept plain probes
  have same : TcpEffect.probing kept = TcpEffect.probing acked :=
    TcpEffect.probing_frame rfl rfl
  by_cases quiet : due → TcpEffect.probing acked = false
  · rw [plain quiet]
    exact .none fun reached => same.trans (quiet reached)
  · obtain ⟨reached, probing⟩ := Classical.not_imp.mp quiet
    have probing := Bool.eq_true_of_not_eq_false probing
    have stands : ¬ (acked.state = .SynSent ∨ acked.state = .SynReceived) := fun opening => by
      rw [TcpEffect.probing_of_una_le_iss (synUnread reached opening)] at probing
      cases probing
    have ⟨_, flat, _, waits⟩ := TcpEffect.probing_iff_waits.mp probing
    obtain ⟨past, runs⟩ : persist.val ≤ now.val ∧ persist.val < seq.FAR.val := persists.elim
      (fun off => (off.2.elim (· waits) (·.elim (· flat) stands)).elim) (· ▸ ended reached)
    have onKept := same.trans probing
    have first (unprobed : acked.retrans.probe_ms = 0#u64) : TcpEffect.probeAt kept = TcpEffect.probeAt acked :=
      (TcpEffect.probeAt_of_unprobed (row := kept) unprobed).trans (TcpEffect.probeAt_of_unprobed unprobed).symm
    have firstDue (unprobed : acked.retrans.probe_ms = 0#u64) :
        TcpEffect.probeDue kept now = TcpEffect.probeDue acked now := by
      rw [TcpEffect.probeDue, same, first unprobed, ← TcpEffect.probeDue]
    cases probes reached probing with
    | early unprobed early =>
      have step := ProbeStep.early (iR := iR) (iM := iM) (eR := eR) (eM := eM) reached onKept (runs.ne ∘ congrArg UScalar.val) unprobed
        ((firstDue unprobed).trans early)
      rw [TcpEffect.probeTimed, first unprobed] at step
      exact step
    | ended probe timeout =>
      obtain ⟨-, counts, counted⟩ | ⟨goesOn, -⟩ := TcpEffect.probe_timeout_cases probing timeout
      · obtain ⟨rfl, el, elapsed, ends⟩ := probeClosed_of_run (stands <| .inr ·) counted
        exact .closed (main := kept) reached onKept (fun unprobed => (firstDue unprobed).trans probe) counts elapsed ends
      · cases goesOn
    | owed probe timeout =>
      obtain ⟨ended, -⟩ | ⟨-, below, rfl⟩ := TcpEffect.probe_timeout_cases probing timeout
      · cases ended
      · have retimed : TcpEffect.settledRow (TcpEffect.probeOwed (TcpEffect.timedOut kept) now) =
            TcpEffect.settledRow (TcpEffect.probeOwed (TcpEffect.timedOut acked) now) := by
          cases handoff : acked.retrans.first_handoff with
          | Deferred => rw [TcpEffect.timedOut_put_off handoff, TcpEffect.timedOut_put_off (row := kept) handoff]; rfl
          | None => rw [TcpEffect.timedOut_counted handoff, TcpEffect.timedOut_counted (row := kept) handoff]; rfl
        exact retimed ▸ .owed reached onKept past (fun unprobed => (firstDue unprobed).trans probe) below

/-- What the probe step reads of the main step's row, besides the host's invariants. -/
structure ProbeReady (main : conn.Conn Bf Rn) (now : U64) : Prop where
  clock : main.now = now
  four : HasFourTuple main.state
  notTw : main.state ≠ .TimeWait
  owes : main.owes = true
  finPast : TcpLayerTopRowReads.FinPastIss main

end

section
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Writing a slot twice is one update of the host after the first write. -/
theorem slotUpdate_again {s mid s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {main after : conn.Conn Bf Rn}
    (first : SlotUpdate mem s mid at_ main) (second : SlotUpdate mem s s' at_ after) :
    SlotUpdate mem mid s' at_ after :=
  { clock := second.clock.trans first.clock.symm
    owed := second.owed.trans first.owed.symm
    owed_start := second.owed_start.trans first.owed_start.symm
    owed_len := second.owed_len.trans first.owed_len.symm
    key_eq := second.key_eq.trans first.key_eq.symm
    generation := second.generation.trans first.generation.symm
    turn := second.turn.trans first.turn.symm
    deferred_mask := second.deferred_mask.trans first.deferred_mask.symm
    deferred_at := second.deferred_at.trans first.deferred_at.symm
    count := second.count.trans first.count.symm
    other := fun j apart => (second.other j apart).trans (first.other j apart).symm
    at_row := second.at_row
    cookies := second.cookies.trans first.cookies.symm
    cookie_ack_mtu := second.cookie_ack_mtu.trans first.cookie_ack_mtu.symm
    device_mtu := second.device_mtu.trans first.device_mtu.symm }

/-- The entries the probe step logs for the row's record, and the record it leaves. -/
inductive ProbeRecord (laws : TcpStorageLaws mem) (s' : Tcp M Bf Rn Rw Ow)
    (main : conn.Conn Bf Rn) (now : U64) (after : conn.Conn Bf Rn) (at_ : Usize) (cs cs' : Nat → List (Inc Msg)) (es : List (CallsEv Msg)) : Prop
  /-- Nothing. -/
  | none (row : after = main) (records : cs' = cs) (log : es = [])
  /-- Nothing: the row waits for its first probe. -/
  | early (ready : ProbeReady main now) (probing : TcpEffect.probing main = true)
      (row : after = TcpEffect.settledRow (TcpEffect.probeTimed main)) (records : cs' = cs) (log : es = [])
  /-- The timeout, a probe owed. -/
  | owed (pre : List (Inc Msg)) (inc : Inc Msg) (ready : ProbeReady main now)
      (probing : TcpEffect.probing main = true)
      (row : after = TcpEffect.settledRow (TcpEffect.probeOwed (TcpEffect.timedOut main) now))
      (before : cs (slotRecordId at_ main) = pre ++ [inc])
      (records : cs' = csAppend cs (slotRecordId at_ main) pre inc
        ((rowProbeEntries main now).map Ev.entry))
      (log : es = (rowProbeEntries main now).map (closeEv (slotRecordId at_ main) inc.pair))
  /-- The timeout that reaches R2, and the close. -/
  | closed (row : after = probeClosed main)
      (log : es = (probeCloseEntries now.val (freshR1 main)).map
        (closeEv (slotRecordId at_ main) (endsToPair main.ends)))
      (records : ClosedRecords laws s' at_ main cs cs')

/-- What the probe step logs is made by a timer. -/
theorem ProbeRecord.timerMade {s' : Tcp M Bf Rn Rw Ow} {main after : conn.Conn Bf Rn} {now : U64} {at_ : Usize}
    {cs cs' : Nat → List (Inc Msg)} {es : List (CallsEv Msg)}
    {B U W D : Type} {r : Rfc (CallsEv Msg) B U W D}
    (record : ProbeRecord laws s' main now after at_ cs cs' es) (own : ∀ e ∈ es, r.Own e) :
    ∀ e ∈ es, TimerMade r e := by
  cases record with
  | none _ _ log | early _ _ _ _ log => subst log; exact fun _ found => absurd found List.not_mem_nil
  | owed _ _ _ _ _ _ _ log | closed _ log => subst log; exact timerMade_of_closeEvs own

/-- A probe step that keeps the connection owes no reset and no reply. -/
theorem ProbeRecord.owedState {s' : Tcp M Bf Rn Rw Ow} {main after : conn.Conn Bf Rn} {now : U64} {at_ : Usize}
    {cs cs' : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)} (record : ProbeRecord laws s' main now after at_ cs cs' es)
    (kept : TcpLayerTickRowForTake.stateClosed after.state = false) :
    HostCalls.owedState (l ++ es) = HostCalls.owedState l := by
  cases record with
  | none _ _ log | early _ _ _ _ log => rw [log, List.append_nil]
  | owed _ _ _ _ _ _ _ log =>
    have quiet (st : OwedState) : owedFrom st es = some st :=
      TcpLayerTopTimersTickShared.owedFrom_append_unchanged fun e there => by
        rw [log] at there
        obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp there
        simp only [rowProbeEntries, expiryEntries, List.mem_cons, List.mem_append] at inside
        rcases inside with rfl | inside | inside
        · rfl
        all_goals
          split at inside
          · rw [List.mem_singleton.mp inside]; rfl
          · cases inside
    rw [owedState_append]
    cases HostCalls.owedState l with
    | none => rfl
    | some st => exact quiet st
  | closed row => rw [row] at kept; cases kept

/-- **The probe step keeps the host's relation.** `mid` is the host with the main step's row
in the slot, `s'` the host the tick leaves. -/
theorem rel_probe_step {mid s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {main after : conn.Conn Bf Rn} {now : U64} {due : Prop}
    {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu mid l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu mid cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws mid cs l)
    (dueInv : DueInv deviceMtu mem laws mid cs l)
    (clock : mid.clock = now) (present : SlotSome mem mid at_ main)
    (step : ProbeStep mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst due main now after)
    (ready : TcpEffect.probing main = true → due → ProbeReady main now)
    (timer : TcpEffect.probing main = true → due → ∀ inc, (cs (slotRecordId at_ main)).getLast? = some inc →
      ProbeTimer main inc.agreed (entries inc.log))
    (unexpired : TcpEffect.probing main = true → due → Unexpired (cs (slotRecordId at_ main)) now)
    (same : after = main → s' = mid)
    (update : SlotUpdate mem mid s' at_ after)
    (reportsKept : mid.reports_owed = true → s'.reports_owed = true)
    (adviceKept : mid.advice_owed = true → s'.advice_owed = true)
    (reportsRaised : after.reports.pending = true → s'.reports_owed = true)
    (adviceRaised : after.incarnation.retrans.negative_advice_owed = true → s'.advice_owed = true) :
    ∃ es cs',
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧
      DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ main → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
        l es now.val now.val ∧
      ProbeRecord laws s' main now after at_ cs cs' es := by
  cases step with
  | none _ =>
    obtain rfl := same rfl
    have empty : l ++ [] = l := List.append_nil l
    refine ⟨[], cs, ?_, fun _ found => absurd found List.not_mem_nil,
      fun _ found => absurd found List.not_mem_nil, ?_, ?_, ?_, ?_,
      fun _ _ => rfl, fun recoverable => ?_, .none rfl rfl rfl⟩ <;> rw [empty]
    · exact rel
    · exact reads
    · exact rows
    · exact notBefore
    · exact dueInv
    · exact recoverable
  | early reached probing runs unprobed _ =>
    have ready := ready probing reached
    have same : TcpEffect.probeAt (TcpEffect.settledRow (TcpEffect.probeTimed main)) = TcpEffect.probeAt main :=
      (TcpEffect.probeAt_of_unprobed (row := TcpEffect.settledRow (TcpEffect.probeTimed main)) unprobed).trans
        (TcpEffect.probeAt_of_unprobed unprobed).symm
    have post := rel_of_slot_update_with_records rel reads rows notBefore dueInv present update reportsKept
      adviceKept rfl rfl rfl rfl rfl rfl rfl rfl (fun _ matched => rmi_tick_tail_of (row := main) (now := now) matched (.inr ⟨rfl, rfl⟩))
      (fun slot => slotInv_host (slotInv_tick_tail (row := main) (now := now) slot ready.four ready.owes (.inr ⟨rfl, rfl⟩)
        (.inr (.inr ⟨rfl, ready.notTw, probing, unprobed, runs⟩)) (TcpEffect.wakeOf_val _)) update.clock reportsKept adviceKept)
      (hdtw := fun _ past _ _ _ => { past with probe := fun _ _ _ => .inr ⟨(congrArg UScalar.val same).le, .inl unprobed⟩ })
    refine ⟨[], cs, ?_, fun _ found => absurd found List.not_mem_nil,
      fun _ found => absurd found List.not_mem_nil, ?_, ?_, ?_, ?_,
      fun _ _ => rfl, fun recoverable => ?_, .early ready probing rfl rfl rfl⟩ <;> rw [List.append_nil]
    · exact post.1
    · exact reads
    · exact post.2.1
    · exact post.2.2.1
    · exact post.2.2.2
    · exact recoverable
  | owed reached probing ended first below =>
    have ready := ready probing reached
    have slot := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueInv present
    obtain ⟨inc, last, matched⟩ := (slot.slot_wf.connected ready.four).matched
    obtain ⟨pre, before⟩ := List.getLast?_eq_some_iff.mp last
    let owedTimers := (TcpEffect.probeOwed (TcpEffect.timedOut main) now).incarnation.timers
    have settled : (TcpEffect.wakeOf owedTimers).val = min main.timers.retransmit.val
        (min seq.FAR.val (min main.timers.time_wait.val
          (min (TcpEffect.probeAgainAt main now).val main.timers.idle.val))) :=
      TcpEffect.wakeOf_val owedTimers
    have probed := rel_probed (wake := TcpEffect.wakeOf owedTimers) rel reads rows notBefore dueInv clock ready.clock present before
      ready.four ready.notTw ready.owes probing ended first ready.finPast (timer probing reached inc last) (unexpired probing reached) below
      settled update reportsKept adviceKept reportsRaised adviceRaised
    exact ⟨_, _, probed.rel, probed.atNow, probed.own, probed.reads, probed.rows, probed.notBefore,
      probed.due, probed.others, probed.onTime, .owed pre inc ready probing rfl before rfl rfl⟩
  | closed reached probing _ counts elapsed ends =>
    have ready := ready probing reached
    have advice : s'.advice_owed = true := adviceRaised (by
      change TcpLayerRetransmitTimeout.adviceOwed main = true
      unfold TcpLayerRetransmitTimeout.adviceOwed
      rw [r1Reached_of_r2Due ends, Bool.true_or])
    obtain ⟨kept, atNow, own, cs', post, postRows, postNotBefore, postDue, records, timed⟩ :=
      rel_probe_closed rel reads rows notBefore dueInv clock ready.clock present ready.four
        ready.notTw probing counts ready.finPast (timer probing reached) (unexpired probing reached) elapsed ends update (reportsRaised rfl)
        advice
    exact ⟨_, cs', kept, atNow, own_of_timerMade own, post, postRows, postNotBefore, postDue, records.off, timed,
      .closed rfl rfl records⟩

end

end TcpLayerTopTimersTickProbe
