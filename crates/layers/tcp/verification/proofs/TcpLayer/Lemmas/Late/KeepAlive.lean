import TcpLayer.Lemmas.Late.KeepAlivesAlike
import TcpLayer.Lemmas.Late.Moved
import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Lemmas.Late.Wake
import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Lemmas.NothingLeft.Text
import TcpLayer.Lemmas.Close.Spec.SlotEnds
import RfcFormTcpHeldSettings
import RfcFormTcpUniqAccepted

/-! # The wake comes no later than the first keep-alive is due

Under every reading of the log, of an established connection that the application did not close, with
nothing outstanding or queued and no keep-alive unanswered: the wake is not later than the keep-alive interval and a
millisecond after its last segment or user call (RFC 9293 3.8.4), unless the layer below put the
connection off at the host's clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerLetGo

/-- With no keep-alive unanswered there is no time of one. -/
theorem no_keepAlive_time {a : Agreed} {log : List (Entry Msg)} (none_ : keepAlivesUnanswered a log = 0) :
    lastKeepAliveTime a log = none := by
  refine List.foldl_rel (r := fun (n : Nat) (t : Option Nat) => n = 0 → t = none) (fun _ => rfl)
    (fun ⟨before, event⟩ _ n t both => ?_) none_
  cases event with
  | sent x more => dsimp only; split <;> simp_all
  | received r more => dsimp only; split <;> simp_all
  | _ => exact both

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {w : U64}

/-- The first keep-alive of a row goes no later than its full interval after the timer's start. -/
private theorem deadline_le {row : conn.Conn Bf Rn} (state : TcpEffect.KeepAliveEligible row.state)
    (on : row.keep_alive_ms ≠ seq.FAR) (empty : row.send.max = row.send.una)
    (owes : row.keep_alive_owed = .No) (first : row.probes_unanswered.val = 0)
    (last : row.last_keep_alive = seq.FAR) (quiet : TcpEffect.probing row = false) :
    keepAliveDeadline row ≤ row.keep_alive_from.val + TcpEffect.fullMs row.keep_alive_ms.val := by
  unfold keepAliveDeadline
  rcases state with state | state | state <;>
    simp only [state, on, empty, owes, first, last, quiet, ne_eq, not_true_eq_false, Bool.true_eq_false,
      Bool.false_eq_true, or_self, ↓reduceIte, Nat.lt_irrefl] <;>
    exact Nat.min_le_left _ _

/-- An established connection that the application did not close sends keep-alives. -/
private theorem state_of_established {own : Nat → List (Inc Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l) {i : Usize} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} (active : ActiveRowInc deviceMtu mem laws s own l i row inc)
    (four : HasFourTuple row.state) (up : established inc.agreed inc.proto = true)
    (open_ : (entries inc.log).any Entry.closeCall = false) :
    TcpEffect.KeepAliveEligible row.state ∧ row.send.iss.val < row.send.max.val := by
  have wf := ((rows.slot_wf i row active.1).connected four)
  have matches_ := active.2.2.2
  simp only [established, Bool.and_eq_true] at up
  have sent : row.send.iss.val < row.send.max.val := by
    by_contra none_
    have h₁ := wf.iss_le_una
    have h₂ := wf.una_le_next
    have h₃ := wf.next_le_max
    have syns := (matches_.unsent_syn_no_syns four (by omega)).1
    have never := TcpLayerTopCloseRowEnd.synAcked_of_iss_none inc.agreed inc.proto
      (TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil _ _ syns)
    rw [never] at up
    cases up.2
  refine ⟨?_, sent⟩
  have acked := (matches_.snd_sync four sent).2.2.2.1
  rw [up.2] at acked
  have past : row.send.iss.val < row.send.una.val := of_decide_eq_true acked.symm
  have syn := (rows.syn_una_iss_sync i row active.1 four).1
  have fin (closing : row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .Closing ∨
      row.state = .LastAck ∨ row.state = .TimeWait) : False := by
    have called := (matches_.fin_called_iff four).mp (matches_.fin_in_closing closing)
    rw [open_] at called
    cases called
  cases state : row.state with
  | Established => exact .inl rfl
  | CloseWait => exact .inr (.inl rfl)
  | SynSent => rw [syn (.inl state)] at past; omega
  | SynReceived => rw [syn (.inr state)] at past; omega
  | Closed => exact (active.2.1 state).elim
  | Listen => rw [state] at four; exact four.elim
  | FinWait1 => exact (fin (.inl state)).elim
  | FinWait2 => exact (fin (.inr (.inl state))).elim
  | Closing => exact (fin (.inr (.inr (.inl state)))).elim
  | LastAck => exact (fin (.inr (.inr (.inr (.inl state))))).elim
  | TimeWait => exact (fin (.inr (.inr (.inr (.inr state))))).elim

/-- The wake is not later than the interval and a millisecond after `t`, when nothing moved after `t`. -/
theorem wake_before_keep_alive (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (on : (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true)
    (up : established inc.agreed inc.proto = true)
    (empty : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt)
    (noText : queued inc.agreed (entries inc.log) = 0) (open_ : (entries inc.log).any Entry.closeCall = false)
    (unanswered : keepAlivesUnanswered inc.agreed (entries inc.log) = 0)
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) {t : Nat}
    (moved : ∀ e ∈ entries inc.log, Moves e → e.time ≤ t) :
    w.val ≤ t + (keepAliveNow tcpEndpointConfig (entries inc.log)).2 + 1 ∨
      TcpTop.PutOff mem s nm := by
  obtain ⟨own, reads₀, rows, notBefore, -⟩ := rel.witness
  have synced : phase inc.agreed inc.proto ≠ .start := by
    intro start
    have quiet := Uniq.phase_eq_start_iff inc.agreed inc.proto
    rw [start] at quiet
    have seen := (Bool.and_eq_true_iff.mp up).1
    simp [Uniq.isStartPhase, Option.isNone_eq_false_iff.mpr seen] at quiet
  have holds : Uniq.tcbsOf inc ≠ [] := by
    unfold Uniq.tcbsOf
    simp [live, synced]
  obtain ⟨i, row, inc₀, active, rfl, four, holds₀, same, scale, sends, closes⟩ :=
    TcpLayerLate.row_same_events rel reads₀ rows reads named member live holds first took
  have proto : Uniq.ProtoRel inc₀.proto inc.proto := .inl same
  have given := reads.1 _ named
  have given₀ := reads₀.1 _ named
  obtain ⟨-, una, nxt, acked⟩ := Uniq.sndState_core_eq inc₀.agreed inc.agreed proto
  have up₀ : established inc₀.agreed inc₀.proto = true := by
    unfold established at up ⊢
    rw [Uniq.peerSyn_isSome_protoRel proto, acked, up]
  obtain ⟨state, sent⟩ := state_of_established rows active four up₀ (closes.trans open_)
  have wf := (rows.slot_wf i row active.1).connected four
  have rest : row.send.max = row.send.una := by
    have said := (active.2.2.2.snd_sync four sent).2
    rw [← una, ← nxt, said.1, said.2.1] at empty
    have h₁ := wf.una_le_next
    have h₂ := wf.next_le_max
    have h₃ := wf.send_room
    have same := congrArg UInt32.toNat empty
    simp only [UInt32.toNat_ofNat'] at same
    exact UScalar.eq_of_val_eq (by omega)
  -- Nothing waits for the window, so no window probe takes the keep-alive's place.
  have quiet : TcpEffect.probing row = false := by
    obtain ⟨_, _, _, trace₀⟩ := given₀.2.2.2.2.2.2.2.2 inc₀ (List.mem_of_getLast? active.2.2.1)
    obtain ⟨_, _, _, trace⟩ := given.2.2.2.2.2.2.2.2 inc member
    have text := (TcpLayerNothingLeft.queued_same trace₀.1 trace.1 trace₀.events_ok trace.events_ok proto sends
      (Bool.and_eq_true_iff.mp up).2 empty).trans noText
    have held := (TcpLayerNothingLeft.all_acked rows active four (Bool.and_eq_true_iff.mp up₀).2
      ((una.trans empty).trans nxt.symm)).2.2
    refine Bool.eq_false_iff.mpr fun on => (TcpEffect.probing_iff_waits.mp on).2.2.2.elim (fun waits => ?_) fun fin => ?_
    · simp only [conn.Conn.send] at *
      omega
    · refine Bool.false_ne_true ((closes.trans open_).symm.trans ((active.2.2.2.fin_called_iff four).mp fun none_ => ?_))
      unfold TcpEffect.finUnsent at fin
      rw [none_] at fin
      cases fin
  -- The settings are the same in every reading.
  have lastD := TcpLayerTopTimersFinished.getLast?_of_not_ended given.2.1 member live
  have ownTcb : (recordAt own (toHostLog l) (slotRecordId i row)).tcbs ≠ [] := by
    rwa [← TcpLayerTopJoin.recordAt_same_reading rel reads₀ rows reads named, Uniq.recordAt_tcbs given lastD]
  have settings := (Uniq.settingsNow_of_held reads₀ named (rel.opened.first _) active.2.2.1 (.inl ownTcb)).trans
    (Uniq.settingsNow_of_held reads named (rel.opened.first _) lastD
      (.inl (by rwa [Uniq.recordAt_tcbs given lastD]))).symm
  have interval : keepAliveNow tcpEndpointConfig (entries inc.log) =
      keepAliveNow tcpEndpointConfig (entries inc₀.log) := by unfold keepAliveNow; rw [settings]
  rw [interval] at on ⊢
  obtain ⟨-, -, -, -, isOn, ms, -⟩ := active.2.2.2.settings_sync
  have onRow : row.keep_alive_ms ≠ seq.FAR := by simpa [isOn] using on
  rw [ms onRow]
  by_cases putOff : RowPutOff s row
  · exact .inr ⟨putOff.2, i, row, active.1, rfl, active.2.1, putOff.1⟩
  left
  obtain ⟨timers, now⟩ := (wake_row rows rel.host_queue active.1 active.2.1 run).1 putOff
  obtain ⟨idle, -, -, armed, owedDue⟩ := notBefore.idle_deadlines_exact i row active.1
  cases owes : row.keep_alive_owed with
  | Owed =>
    rcases (owedDue owes rest).2.2 ⟨state, rest, quiet⟩ with ready | bit
    · rw [now (.inl ⟨fun p plan => TcpLayerTopTimersPlan.keep_alive_owed_plan_not_nothing mem row p plan
        ⟨state, rest, quiet⟩ owes, ready⟩)]; exact Nat.zero_le _
    · rw [now (.inr bit)]; exact Nat.zero_le _
  | No =>
    have unanswered₀ : keepAlivesUnanswered inc₀.agreed (entries inc₀.log) = 0 := by
      obtain ⟨front₁, front₂, tail, log₁, log₂, one, two, along⟩ :=
        TcpLayerLate.log_alike_of_row rel reads₀ rows reads named member live holds active rfl holds₀ same scale sends
      have alike := TcpLayerLate.keepAlivesUnanswered_alike one two along tail.length
      rw [List.take_length, ← log₁, ← log₂] at alike
      exact alike.trans unanswered
    obtain ⟨probes, -, -, -, rests⟩ := active.2.2.2.alive_sync four
    obtain ⟨last, start⟩ := rests state rest
    have idleOn : row.idle = .On := by
      cases idle : row.idle with
      | On => rfl
      | Off => exact (onRow ((rows.slot_wf i row active.1).idle_off_iff.mp idle).1).elim
    have movedOwn := start idleOn
    obtain ⟨e, there, moves, late⟩ := moved_every_reading given₀ given (rows.reopen_no_syn_data _ named)
      (rows.listen_start_clean _ named) active.2.2.1 member proto live (by
        obtain ⟨j, e, at_, segment⟩ := Uniq.segment_of_not_start synced
        exact ⟨e, List.mem_of_getElem? at_, segment⟩) movedOwn
    have bound := moved e there moves
    have due := deadline_le state onRow rest owes (by omega) (last (no_keepAlive_time unanswered₀)) quiet
    unfold TcpEffect.fullMs at due
    have at_ := (armed idleOn).1
    have wakes := notBefore.timers_wake_eq i row active.1
    omega

end TcpLayerLetGo
