import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Output.Probing
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Late.Window.RowShut

/-! # A probe is owed only after the clock's first millisecond

A row owes a probe of the closed window once its timeout is over (`WindowWaits.closed`, RFC 9293 section 3.8.6.1), and a
timeout is at least a millisecond. So the persist timer that an opening window sets at once (`zwp_acked`) is never at
time zero. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersWaits

/-- The probes counted for what waits are segments of the log. -/
private theorem time_of_probesSince {M : Type} {a : Agreed} {log : List (Entry M)} {t : Nat}
    (went : t ∈ probesSince a log) : ∃ e ∈ log, e.time = t := by
  induction log using List.reverseRecOn with
  | nil => cases went
  | append_singleton log e ih =>
    have older (old : t ∈ probesSince a log) : ∃ e' ∈ log ++ [e], e'.time = t :=
      let ⟨e', inside, time⟩ := ih old
      ⟨e', List.mem_append_left _ inside, time⟩
    rw [probesSince_snoc] at went
    split at went
    case isFalse => cases went
    cases e with
    | sent x m =>
      dsimp only at went
      split at went
      · exact (List.mem_cons.mp went).elim
          (fun now => ⟨_, List.mem_append_right _ List.mem_cons_self, now.symm⟩) older
      · exact older went
    | _ => exact older went

variable {deviceMtu : Aeneas.Std.U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- A row that owes a probe has its clock past zero. -/
private theorem probe_owed_late (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (notTw : row.state ≠ .TimeWait)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey)) (member : inc ∈ cs nm)
    (waits : WindowWaits row inc.agreed (entries inc.log)) (rto : 1 ≤ row.rtt.rto.val)
    (times : ∀ e ∈ entries inc.log, e.time ≤ row.now.val) (owed : row.retrans.probe_owed = .Owed) :
    0 < row.now.val := by
  obtain ⟨shut, flight, acked, -⟩ :=
    TcpEffect.probing_iff.mp ((matched.window_probe_sync.asks four notTw).probing (.inr owed))
  have rested := TcpLayerLate.restedWith_of_row reads member matched four notTw shut flight acked
  have far : 60000 < seq.FAR.val := by rw [seq.FAR_val]; decide
  by_cases waiting : DataWaits inc.agreed (entries inc.log)
  swap
  · exact nomatch (waits.calm notTw rested waiting).owed.symm.trans owed
  have timed := waits.closed notTw ⟨waiting, rested.2⟩
  by_cases first : row.retrans.probe_ms = 0#u64
  · have {last} (went : last ∈ (probesSince inc.agreed (entries inc.log)).head?) : 0 < row.now.val :=
      Nat.zero_lt_of_lt ((timed.first first).restarted last went).2.2
    cases went : probesSince inc.agreed (entries inc.log) with
    | cons last earlier => exact this (by rw [went]; rfl)
    | nil =>
      have over := (timed.first first).over
      rw [went, TcpEffect.rtoMs_val] at over
      have over := over.resolve_right (·.elim (fun no => nomatch no.symm.trans owed) (·.1 rfl))
      change min row.rtt.rto.val seq.FAR.val ≤ 2 * (_ - row.retrans.una_since.val) at over
      omega
  · obtain ⟨last, earlier, since, next⟩ := timed.next first
    have went : last ≤ row.now.val := by
      obtain ⟨e, inside, time⟩ := time_of_probesSince (since ▸ List.mem_cons_self : last ∈ probesSince _ _)
      exact time ▸ times e inside
    have some_ : 0 < row.retrans.probe_ms.val := Nat.pos_of_ne_zero fun zero => first (UScalar.eq_of_val_eq zero)
    have capped := next.capped
    by_cases ends : last + row.retrans.probe_ms.val < seq.FAR.val
    · have over := (next.over ends).resolve_right fun no => nomatch no.1.symm.trans owed
      omega
    · omega

/-- `probe_owed_late` of an open row whose clock is the host's. -/
theorem probe_owed_late_of_slot {s : Tcp M Bf Rn Rw Ow} {i : Usize}
    (clock : ClockInv mem laws config key cookieKey deviceMtu s l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (present : SlotSome mem s i row)
    (state : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (last : (cs (slotRecordId i row)).getLast? = some inc)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (now : s.clock.val ≤ row.now.val) (owed : row.retrans.probe_owed = .Owed) : 0 < row.now.val := by
  obtain ⟨four, notTw, live⟩ : HasFourTuple row.state ∧ row.state ≠ .TimeWait ∧ row.state ≠ .Closed := by
    rcases state with e | e | e | e | e | e <;> rw [e] <;> exact ⟨trivial, nofun, nofun⟩
  exact probe_owed_late matched four notTw reads (List.mem_of_getLast? last)
    (due.window_waits i row inc ⟨present, live, last, matched⟩)
    (Nat.le_trans (by decide) ((rows.slot_wf i row present).connected four).rto_min)
    (fun e inside => (TcpLayerTopRecoverable.entries_time_le_of_hostReads reads clock.host_time_le matched.in_names inc
      (List.mem_of_getLast? last) e inside).trans now) owed

end TcpLayerTopTimersWaits
