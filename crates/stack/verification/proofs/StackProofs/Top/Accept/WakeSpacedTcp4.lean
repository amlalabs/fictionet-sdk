import TcpLayer.Top.Wake.RowWakes
import StackProofs.Top.Accept.DialNow
import StackProofs.Top.Accept.DialPathReasons
import StackProofs.Top.Accept.EcnHeldOfHold
import StackProofs.Top.Accept.LastMoved
import StackProofs.Top.Accept.PutOffAtRest
import StackProofs.Top.Accept.ResetAtRest
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Calls.IoAnswersCore
import TcpLayer.Top.Calls.NothingLeftData
import TcpLayer.Top.Calls.NothingLeftFin
import TcpLayer.Top.Calls.NothingLeftReset
import TcpLayer.Top.Calls.NothingLeftSyn
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.OpenWindowSizes

/-! # TCP packets that want to go at the start of a rest are held at any later rest

A dial that has begun and sent no SYN yet, a connection that may send, or the first reset TCP owes at the start of a
rest (`from_`) was put off by the layers below then, so its path is still held at any later rest (`clockU`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {from_ clockU : Int}

/-- With no window to fill, nothing may go. -/
private theorem no_room {c : Inc fictionet_interface_datagrams.IcmpMessage}
    {log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)} {mss : Nat} (segment : 0 < mss)
    (wide : 0 < (sndState c.agreed (proj (entries log))).maxWnd) : ¬ MaySend c log mss 0
  | .data waits rule => by omega
  | .fin _ room _ _ => by omega

/-- At rest, a dial that has begun and sent no SYN yet was put off, and its connection goes the path of the dial. -/
theorem syn_put_off (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf from_)) {d : Dial}
    (dialled : d ∈ g.dials)
    (none_ : ConnectionNow codeOffsets s r d.nm fun c log =>
      (phase c.agreed (proj (entries log)) ≠ .start ∨ activeOpen log = true) ∧
        ended (proj (entries log)) = false ∧ ourSyns (proj (entries log)) = []) :
    TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
        (tcpNameId d.nm) ∧
      ∃ c, ConnectionNow codeOffsets s r d.nm (fun c' _ => c' = c) ∧ connectionPath r d.nm c = d.path r := by
  obtain ⟨_, _, _, named, reads, now_, _, begun, live, unsent⟩ := none_
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  obtain ⟨_, run, later⟩ := rest.tcp_wake_past stood.with_.reached stood.with_.table.ready
  have put := TcpTop.nothing_left_syn stood.with_.reached.tcp.1 (TcpTop.row_wakes stood.with_.reached.tcp.1 run) later reads named now_ live begun unsent
  refine ⟨put, ?_⟩
  obtain ⟨csD, cD, logD, namedD, readsD, nowD, tookD, overD | ⟨endsD, _⟩⟩ := stood.with_.dial_now dialled
  · obtain ⟨-, i, row, ⟨_, _, _, read⟩, same, open_, -⟩ := put
    have nmEq : ({ row := i, generation := row.generation } : fictionet_interface_streams.tcp.TcpName) = d.nm :=
      tcpNameId_inj same
    obtain ⟨rfl, gen⟩ : i = d.nm.row ∧ row.generation = d.nm.generation :=
      ⟨congrArg (·.row) nmEq, congrArg (·.generation) nmEq⟩
    obtain ⟨_, _, allReadings⟩ := TcpTop.open_row_core stood.with_.reached.tcp.1 read gen open_
    obtain ⟨_, readsD', nowD'⟩ := reads_at_model stood.with_.holds stood.with_.records namedD readsD nowD
    obtain ⟨_, _, now'', liveD, -⟩ := allReadings csD readsD'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (nowD'.symm.trans now''))
    rw [liveD] at overD
    cases overD
  · exact ⟨cD, ⟨csD, cD, logD, namedD, readsD, nowD, tookD, rfl⟩, dial_path endsD⟩

/-- A dial that has begun and sent no SYN yet at `from_` is held at any later rest `clockU`. -/
theorem syn_held_at_rest (stood : Stood codeOffsets s n state m g r)
    (atStart : AtRest state (msOf from_)) (restU : AtRest state (msOf clockU))
    {d : Dial} (dialled : d ∈ g.dials)
    (none_ : ConnectionNow codeOffsets s r d.nm fun c log =>
      (phase c.agreed (proj (entries log)) ≠ .start ∨ activeOpen log = true) ∧
        ended (proj (entries log)) = false ∧ ourSyns (proj (entries log)) = []) :
    Held s r False (msOf clockU) (d.path r) := by
  obtain ⟨put, _, current, path⟩ := syn_put_off stood atStart dialled none_
  exact path ▸ put_off_held stood restU current put

/-- At rest, a connection that may send was put off. -/
theorem segment_put_off (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf from_))
    {nm : fictionet_interface_streams.tcp.TcpName}
    (may : ConnectionNow codeOffsets s r nm fun c log => MayGo c log ∧
      ¬ (0 < queued c.agreed (entries log) ∧ AwaitsTick c.agreed (entries log) (msOf from_)) ∧
      ¬ EcnHeld c.agreed (entries log) (msOf from_)) :
    TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
      (tcpNameId nm) := by
  obtain ⟨_, c, log, named, reads, now_, took, ⟨live, mayGo⟩, noTick, noHold⟩ := may
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  obtain ⟨_, run, later⟩ := rest.tcp_wake_past stood.with_.reached stood.with_.table.ready
  have rel := stood.with_.reached.tcp.1
  rcases mayGo with ⟨asked, unsent⟩ | ⟨open_, idle, _, base, window, on, unheld, offered, send⟩
  · exact TcpTop.nothing_left_syn rel (TcpTop.row_wakes rel run) later reads named now_ live (.inl (by simp [asked])) unsent
  have room : 0 < window := Nat.pos_of_ne_zero fun zero => unheld (.inl ⟨base, zero ▸ offered⟩)
  obtain ⟨member, rfl⟩ := TcpTop.open_now reads named now_
  obtain ⟨wide, segment⟩ := TcpTop.open_window_sizes reads named member on offered room
  unfold announced at send
  split at send
  case isFalse => exact (no_room segment wide send).elim
  case isTrue ahead =>
    cases send with
    | data waits rule =>
      rcases TcpTop.nothing_left_data_but_text_left rel (TcpTop.row_wakes rel run) (stood.tcp_clock.trans rest.clock) later reads named now_ live
        open_ idle on unheld offered waits codeOffsets.option (fun _ _ => rfl) took rule with
        put | ⟨highest, reached⟩ | hold | ⟨stamps, full⟩
      · exact put
      · change maxOfferedEdge c.agreed (proj (entries c.log)) = _ at highest
        rw [highest, Option.all_some] at ahead
        exact (Bool.false_ne_true (reached.symm.trans ahead)).elim
      · exact (noHold (ecnHeld_of_hold hold (by push_cast; linarith))).elim
      · exact (noTick ⟨waits, stamps, full⟩).elim
    | fin none_ _ asked unsent =>
      exact (TcpTop.nothing_left_fin rel (TcpTop.row_wakes rel run) later reads named now_ live open_ idle none_ (closeCall_eq ▸ asked) unsent
        (option := codeOffsets.option) (fun _ _ => rfl) (fun syn more is => (took syn more is).2) offered room ahead).resolve_right
        fun hold => noHold (ecnHeld_of_hold hold (by push_cast; linarith))

/-- A connection that may send at `from_` is held at any later rest `clockU`. -/
theorem segment_held_at_rest (stood : Stood codeOffsets s n state m g r)
    (atStart : AtRest state (msOf from_)) (restU : AtRest state (msOf clockU))
    {nm : fictionet_interface_streams.tcp.TcpName} {hop : List UInt8}
    (may : ConnectionNow codeOffsets s r nm fun c log => MayGo c log ∧
      ¬ (0 < queued c.agreed (entries log) ∧ AwaitsTick c.agreed (entries log) (msOf from_)) ∧
      ¬ EcnHeld c.agreed (entries log) (msOf from_) ∧
      HasSource s r (connectionPath r nm c).source ∧ GoesTo s r (msOf from_) (connectionPath r nm c) hop) :
    ConnectionNow codeOffsets s r nm fun c log => (MayGo c log ∧
      ¬ (0 < queued c.agreed (entries log) ∧ AwaitsTick c.agreed (entries log) (msOf from_)) ∧
      ¬ EcnHeld c.agreed (entries log) (msOf from_)) ∧
      HasSource s r (connectionPath r nm c).source ∧
      GoesTo s r (msOf from_) (connectionPath r nm c) hop ∧
      Held s r False (msOf clockU) (connectionPath r nm c) := by
  obtain ⟨cs, c, log, named, reads, now_, took, mayGo, noTick, noHold, src, goes⟩ := may
  have put := segment_put_off stood atStart ⟨cs, c, log, named, reads, now_, took, mayGo, noTick, noHold⟩
  exact ⟨cs, c, log, named, reads, now_, took, ⟨mayGo, noTick, noHold⟩, src, goes,
    put_off_held stood restU ⟨cs, c, log, named, reads, now_, took, rfl⟩ put⟩

/-- The first reset TCP owes at `from_` is held at any later rest `clockU`. -/
theorem reset_held_at_rest (stood : Stood codeOffsets s n state m g r)
    (atStart : AtRest state (msOf from_)) (restU : AtRest state (msOf clockU))
    {st : OwedState} (owed : owedState (TcpLayerTopJoin.project r.tcpLog) = some st)
    {q : QueuedReply} {others : List QueuedReply}
    (first : st.replies ++ st.aborts.map Prod.snd = q :: others) :
    Held s r False (msOf clockU) (pathOf (endsOf q).1 (endsOf q).2 (serviceOf q)) := by
  obtain ⟨_, run, later⟩ := atStart.tcp_wake_past stood.with_.reached stood.with_.table.ready
  exact reset_put_off_held stood restU owed first
    (TcpTop.nothing_left_reset stood.with_.reached.tcp.1 run later (stood.with_.records.tcpLog ▸ owed) first)

end StackAccept
