import TcpLayer.Lemmas.Late.Moved
import TcpLayer.Lemmas.Late.Wake
import TcpLayer.Lemmas.NothingLeft.OpenRow
import TcpLayer.Lemmas.Close.Spec.SlotEnds
import RfcFormTcpHeldSettings
import RfcFormTcpUniqAccepted

/-! # The wake comes no later than the first keep-alive is due

Under every reading of the log, of an established connection that the application did not close, with
nothing outstanding and no keep-alive unanswered: the wake is not later than the keep-alive interval and a
millisecond after its last segment or user call (RFC 9293 3.8.4), unless the layer below put the
connection off at the host's clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerLetGo

/-- The keep-alives unanswered are the same in two readings. -/
theorem keepAlivesUnanswered_protoRel (a₁ a₂ : Agreed) {p₁ p₂ : List Event} (rel : Uniq.ProtoRel p₁ p₂) :
    keepAlivesUnanswered a₁ p₁ = keepAlivesUnanswered a₂ p₂ := by
  refine Uniq.foldl_withPrefix_congr rel.length (fun k e₁ e₂ at₁ at₂ n => ?_) 0
  obtain ⟨-, una, nxt, acked⟩ := Uniq.sndState_core_eq a₁ a₂ (rel.take k)
  rcases rel.event at₁ at₂ with rfl | ⟨y₁, y₂, rfl, rfl, -, -, act₁, act₂⟩
  · have form (x) : keepAliveForm (sndState a₁ (p₁.take k)) x = keepAliveForm (sndState a₂ (p₂.take k)) x := by
      unfold keepAliveForm
      rw [una, nxt, acked]
    cases e₁ with
    | sent x => dsimp only; rw [form]
    | _ => rfl
  · simp [act₁, act₂]

/-- With no keep-alive unanswered there is no time of one. -/
theorem no_keepAlive_time {a : Agreed} {p : List Event} (none_ : keepAlivesUnanswered a p = 0) :
    lastKeepAliveTime a p = none := by
  suffices every : ∀ (l : List (List Event × Event)) (n : Nat) (t : Option Nat), (n = 0 → t = none) →
      l.foldl (fun n pe => match pe.2 with
        | .sent x => if keepAliveForm (sndState a pe.1) x.seg then n + 1 else n
        | .received r => if r.d.action == .process then 0 else n
        | _ => n) n = 0 →
      l.foldl (fun t pe => match pe.2 with
        | .sent x => if keepAliveForm (sndState a pe.1) x.seg then some x.t else t
        | .received r => if r.d.action == .process then none else t
        | _ => t) t = none from every _ 0 none (fun _ => rfl) none_
  intro l
  induction l with
  | nil => intro n t both zero; exact both zero
  | cons first rest ih =>
    intro n t both zero
    refine ih _ _ ?_ zero
    rcases first with ⟨before, event⟩
    cases event with
    | sent x => dsimp only; split <;> first | exact both | (intro h; omega)
    | received r => dsimp only; split <;> first | exact both | (intro _; rfl)
    | _ => exact both

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {w : U64}

/-- The first keep-alive of a row goes no later than its full interval after the timer's start. -/
private theorem deadline_le {row : conn.Conn Bf Rn} (state : TcpEffect.KeepAliveEligible row.state)
    (on : row.keep_alive_ms ≠ seq.FAR) (empty : row.send.max = row.send.una)
    (owes : row.keep_alive_owed = .No) (first : row.probes_unanswered.val = 0)
    (last : row.last_keep_alive = seq.FAR) :
    keepAliveDeadline row ≤ row.keep_alive_from.val + TcpEffect.fullMs row.keep_alive_ms.val := by
  unfold keepAliveDeadline
  rcases state with state | state | state <;>
    simp only [state, on, empty, owes, first, last, ne_eq, not_true_eq_false, Bool.true_eq_false,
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
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (on : (keepAliveNow tcpEndpointConfig (entries inc.log)).1 = true)
    (up : established inc.agreed inc.proto = true)
    (empty : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt)
    (open_ : (entries inc.log).any Entry.closeCall = false)
    (first : keepAlivesUnanswered inc.agreed inc.proto = 0) {t : Nat}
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
  obtain ⟨i, row, inc₀, active, rfl, four, proto, -, closes⟩ :=
    TcpLayerNothingLeft.row_of_open rel reads₀ rows reads named member live holds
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
    rcases (owedDue owes rest).2.2 state with ready | bit
    · rw [now (.inl ⟨fun p plan => TcpLayerTopTimersPlan.keep_alive_owed_plan_not_nothing mem row p plan
        state owes rest, ready⟩)]; exact Nat.zero_le _
    · rw [now (.inr bit)]; exact Nat.zero_le _
  | No =>
    have first₀ : keepAlivesUnanswered inc₀.agreed inc₀.proto = 0 :=
      (keepAlivesUnanswered_protoRel _ _ proto).trans first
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
    have due := deadline_le state onRow rest owes (by omega) (last (no_keepAlive_time first₀))
    unfold TcpEffect.fullMs at due
    have at_ := (armed idleOn).1
    have wakes := notBefore.timers_wake_eq i row active.1
    omega

end TcpLayerLetGo
