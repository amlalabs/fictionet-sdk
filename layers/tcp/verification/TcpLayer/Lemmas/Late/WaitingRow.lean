import TcpLayer.Lemmas.NothingLeft.RowAcked
import TcpLayer.Inv.TopInv.RowDefs.WindowWaits
import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Lemmas.Late.RowWake
import TcpLayer.Lemmas.NothingLeft.AllAcked
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel

/-! # The row of a connection whose data waits with nothing in flight

`row_of_wait`: the invariant's reading of the row's log shows what waits as any other reading does. The two logs
share their tail, and after every part of it both show the same window, the same data in flight and the same text
queued. So a condition on these stands in both from the same entry on (`stood_alike`). The row is open, and what it
owes may go (`owes_now`); where the hold of an ECN-Echo keeps it, the log has the echo (`hold_ends`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerRtoWhole TcpLayerEcnEcho

set_option autoImplicit false

namespace TcpLayerLate

/-- What stands in one reading from the entry `e` on stands in the other from `e` on, if it follows after every part of
the tail and asks for an open connection: before the tail none is open. -/
theorem stood_alike {Message : Type} {front₁ front₂ tail : List (Entry Message)} {a : Agreed}
    {P₁ P₂ : List (Entry Message) → Prop} (one : Uniq.Front front₁)
    (alike : ∀ n, P₂ (front₂ ++ tail.take n) → P₁ (front₁ ++ tail.take n))
    (open_ : ∀ past, P₁ past → established a (proj past) = true) {k : Nat} {e : Entry Message}
    (stood : StoodFrom P₂ (front₂ ++ tail) (k + 1)) (at_ : (front₂ ++ tail)[k]? = some e) :
    ∃ i, StoodFrom P₁ (front₁ ++ tail) (i + 1) ∧ (front₁ ++ tail)[i]? = some e := by
  have holds (n : Nat) (from_ : k < front₂.length + n) (inside : n ≤ tail.length) : P₁ (front₁ ++ tail.take n) := by
    have there := stood.2 (front₂.length + n) from_ (by rw [List.length_append]; omega)
    rw [List.take_length_add_append] at there
    exact alike n there
  have late : front₂.length ≤ k := by
    by_contra early
    have start := open_ _ (holds 0 (by omega) (Nat.zero_le _))
    rw [List.take_zero, List.append_nil, ← List.take_length (l := front₁),
      (Unsent.of_front one front₁.length).established] at start
    cases start
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le late
  have size := stood.1
  rw [List.length_append] at size
  refine ⟨front₁.length + n, ⟨by rw [List.length_append]; omega, fun j low high => ?_⟩, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show front₁.length ≤ j by omega)
    rw [List.length_append] at high
    rw [List.take_length_add_append]
    exact holds m (by omega) (by omega)
  · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at at_ ⊢
    exact at_

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {own cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv}

theorem row_of_wait (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) (waits : DataWaits inc.agreed (entries inc.log)) :
    ∃ at_ row inc₀, ActiveRowInc deviceMtu mem laws s own l at_ row inc₀ ∧ slotRecordId at_ row = nm ∧
      HasFourTuple row.state ∧ DataWaits inc₀.agreed (entries inc₀.log) ∧
      ∃ front₁ front₂ tail, entries inc₀.log = front₁ ++ tail ∧ entries inc.log = front₂ ++ tail ∧
        Uniq.Front front₁ ∧
        ∀ n, (SameProto inc₀.agreed inc.agreed (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
          SameView inc₀.agreed inc.agreed (front₁ ++ tail.take n) (front₂ ++ tail.take n)) ∧
          queued inc₀.agreed (front₁ ++ tail.take n) = queued inc.agreed (front₂ ++ tail.take n) := by
  obtain ⟨open_, idle, what⟩ := waits
  have tcb := TcpLayerNothingLeft.holds_tcb live
    (.inl fun start => nomatch (phase_synchronized_of_established open_).symm.trans start)
  obtain ⟨at_, row, inc₀, active, rfl, four, tcb₀, proto, scale, sends, closes⟩ :=
    row_same_events rel reads₀ rows reads named member live tcb first took
  obtain ⟨front₁, front₂, tail, log₁, log₂, one, -, along⟩ :=
    log_alike_of_row rel reads₀ rows reads named member live tcb active rfl tcb₀ proto scale
  rw [log₁, log₂, SendStream.sendStream_append, SendStream.sendStream_append] at sends
  have text (n : Nat) : queued inc₀.agreed (front₁ ++ tail.take n) = queued inc.agreed (front₂ ++ tail.take n) := by
    unfold queued written
    rw [SendStream.sendStream_append, SendStream.sendStream_append, List.append_cancel_right sends, (along n).2.sent]
  have whole := And.intro (along tail.length).1 (text tail.length)
  rw [List.take_length, ← log₁, ← log₂] at whole
  obtain ⟨same, waiting⟩ := whole
  refine ⟨at_, row, inc₀, active, rfl, four, ⟨same.established.trans open_,
    same.core.2.1.trans (idle.trans same.core.2.2.1.symm), ?_⟩, front₁, front₂, tail, log₁, log₂, one,
    fun n => ⟨along n, text n⟩⟩
  rw [waiting, closes]
  exact what.imp_right (.imp_right (congrArg ourFinSeq proto).trans)

/-- What waits by the log waits in the row, whose connection is open. -/
theorem waits_open (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l) {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (four : HasFourTuple row.state)
    (waits : DataWaits inc.agreed (entries inc.log)) :
    TcpLayerTopTimersWaits.Waits row ∧
      (row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait ∨
        row.state = .Closing ∨ row.state = .LastAck) := by
  obtain ⟨up, idle, what⟩ := waits
  obtain ⟨past, all, len⟩ := TcpLayerNothingLeft.all_acked rows active four ((Bool.and_eq_true _ _).mp up).2 idle
  have waiting : TcpLayerTopTimersWaits.Waits row := by
    rcases what with text | ⟨asked, noFin⟩
    · have next : row.send.next.val ≤ row.send.una.val :=
        all ▸ ((rows.slot_wf i row active.1).connected four).next_le_max
      exact .of_text (by rw [Nat.sub_eq_zero_of_le next]; omega)
    · exact .of_queued (TcpLayerNothingLeft.fin_queued active four asked noFin)
  exact ⟨waiting, (TcpLayerTopTimersQuiet.quietRowWf_of_rel rel active.1).waits_open.opened active.2.1 past waiting⟩

theorem owes_now (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l) {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (four : HasFourTuple row.state)
    (waits : DataWaits inc.agreed (entries inc.log)) (owes : RowReadyOrDeferred row) : OwesNow mem row := by
  obtain ⟨waiting, open_⟩ := waits_open rel rows active four waits
  refine owes.imp_left fun owes => ⟨fun p plan nothing => ?_, owes⟩
  subst nothing
  exact TcpLayerTopTimersPlan.plan_ne_nothing_of_waits _ _ _ _ row _ open_ (conn.Conn.unsent_eq _ _ _ _ row)
    ((TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val row)).mpr waiting) plan

/-- The hold of an ECN-Echo (RFC 3168 6.1.2) ends within the longest timeout, and the log has the echo. -/
theorem hold_ends (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (rows : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s own l) {i : Usize}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} (active : ActiveRowInc deviceMtu mem laws s own l i row inc)
    (four : HasFourTuple row.state) (waits : DataWaits inc.agreed (entries inc.log))
    (hold : row.ecn.timer_hold = true) : row.timers.retransmit.val ≤ s.clock.val + 60000 ∧
      EchoHoldsUntil tcpEndpointConfig.rto inc.agreed (entries inc.log) row.timers.retransmit.val := by
  have timed : row.state ≠ .TimeWait := by
    rcases (waits_open rel rows.rows active four waits).2 with is | is | is | is | is | is <;> rw [is] <;> nofun
  obtain ⟨_, _, _, _, _, ends⟩ := (rel.clock_inv.row_ecn_hold_clock i row active.1 four timed hold).2
  have := rel.clock_inv.row_now_le i row active.1
  have start := (rows.recovery active.1 active.2.2.1).hold_start
  have idle := (TcpLayerNothingLeft.row_acked active.2.2.2 four ((rows.rows.slot_wf i row active.1).connected four)
    (Bool.and_eq_true_iff.mp waits.1).2 waits.2.1).2.1
  rw [start.timer ⟨four, timed⟩ hold idle]
  exact ⟨by omega, start.held ⟨four, timed⟩ hold⟩

end TcpLayerLate
