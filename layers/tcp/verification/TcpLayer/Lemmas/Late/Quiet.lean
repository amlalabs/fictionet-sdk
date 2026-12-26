import TcpLayer.Lemmas.Late.Connection
import TcpLayer.Lemmas.Late.PutOff

/-! # What is due on a row after a `prepare` that has no segment

An ACK of 500 ms or more waits for the layer below, and no TIME-WAIT is past its two MSL. Both under every
reading of the log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {h h' : List LayerEv}

/-- Where the entry `i` with the event `x` stands in the protocol log. -/
theorem proj_at {entries_ : List (Entry Msg)} {i : Nat} {e : Entry Msg} {x : Event}
    (there : entries_[i]? = some e) (event : e.event? = some x) :
    (proj entries_)[(proj (entries_.take i)).length]? = some x ∧
      (proj entries_).take (proj (entries_.take i)).length = proj (entries_.take i) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp there
  have split : proj entries_ = proj (entries_.take i) ++ x :: proj (entries_.drop (i + 1)) := by
    have rest : proj (entries_.drop i) = x :: proj (entries_.drop (i + 1)) := by
      rw [List.drop_eq_getElem_cons inside, proj, List.filterMap_cons, event]; rfl
    rw [← rest, ← Uniq.proj_append, List.take_append_drop]
  rw [split]
  exact ⟨by simp, by simp⟩

/-- An event of the protocol log after the entry `i` is an entry after `i`. -/
theorem of_proj_at {entries_ : List (Entry Msg)} {i k : Nat} {x : Event}
    (there : (proj entries_)[k]? = some x) (after : (proj (entries_.take i)).length ≤ k) :
    ∃ j e, i ≤ j ∧ entries_[j]? = some e ∧ e.event? = some x := by
  conv at there => lhs; rw [← List.take_append_drop i entries_, Uniq.proj_append]
  rw [List.getElem?_append_right after] at there
  obtain ⟨e, member, event⟩ := List.mem_filterMap.mp (List.mem_of_getElem? there)
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp member
  exact ⟨i + j, e, Nat.le_add_right _ _, by rw [← at_, List.getElem?_drop], event⟩

/-- What came at the entry `i` and no later entry acknowledges is unacknowledged in the protocol log. -/
theorem unacked_of_entries {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {c : Inc Msg} {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (ok : c.Ok cfgOf secret tolPpm cfg staleOffer handedOff) {i : Nat} {x : Rx} {more : RecvMore}
    (came : (entries c.log)[i]? = some (.received x more))
    (owes : needsAck c.agreed (proj ((entries c.log).take i)) x = true)
    (none_after : ∀ j t more, i < j → (entries c.log)[j]? = some (.sent t more) →
      acksRx c.agreed (proj ((entries c.log).take i)) x t = false) :
    Unacked c (proj ((entries c.log).take i)).length x := by
  obtain ⟨_, _, _, trace⟩ := ok
  obtain ⟨at_, before⟩ := proj_at came (x := .received x) rfl
  refine ⟨at_, (congrArg (needsAck c.agreed · x) before).trans owes, fun k t later sent => ?_⟩
  obtain ⟨j, e, from_, there, event⟩ := of_proj_at (i := i) sent (Nat.le_of_lt later)
  obtain ⟨more', rfl⟩ : ∃ more', e = .sent t more' := by
    have shape := trace.1 e (List.mem_of_getElem? there)
    cases e with
    | sent t' more' => cases event; exact ⟨_, rfl⟩
    | wire e' => cases event; exact shape.elim
    | user _ call => cases call <;> cases event
    | _ => cases event
  have ne : i ≠ j := by rintro rfl; rw [came] at there; cases there
  exact (congrArg (acksRx c.agreed · x t) before).trans (none_after j t more' (by omega) there)

/-- An ACK owed for 500 ms or more waits for the layer below. -/
theorem late_ack_waits (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (after : TcpTopRel mem laws config key cookieKey deviceMtu s' l' h') {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l') cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l')) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {i : Nat} {x : Rx} (owed : Unacked inc i x)
    (over : x.t + ackDelayMs ≤ max s.clock.val (callTime now)) :
    Tcp.waits_below mem s' = ok true ∧ CallsEv.deferred (max s.clock.val (callTime now)) nm ∈ l' := by
  obtain ⟨own, reads₀, rows, -, due⟩ := after.witness
  obtain ⟨at_, row, inc₀, active, rfl, owed₀⟩ := row_owes reads₀ rows reads named member live owed
  by_cases putOff : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0
  · exact (put_off_now rel run after.host_queue active.1 active.2.1 putOff).2
  exfalso
  obtain ⟨open_, -, -, where_⟩ :=
    due.ack_deadline_armed at_ row inc₀ i x active owed₀.1 owed₀.2.1 owed₀.2.2
  obtain ⟨quiet, -, late⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet mem now rel run at_ row active.1
    (fun deferred => putOff deferred.2)
  rcases where_ with ⟨-, owes⟩ | ⟨-, deferred, -⟩ | ⟨armed, inTime⟩
  · rcases quiet with idle | ⟨-, closed, -⟩
    · rw [idle] at owes; cases owes
    · exact open_ closed
  · exact putOff deferred
  · have past := late armed
    change _ < row.timers.ack.val at past
    omega

/-- A connection in TIME-WAIT is before its two MSL at `now` when the timer of its row is after `now`. -/
theorem time_wait_not_over_of_rows (after : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (waits : timeWait inc.agreed inc.proto = true) {now : Nat}
    (rows_ : ∀ at_ row, SlotSome mem s at_ row → row.state = .TimeWait → now < row.timers.time_wait.val) :
    now < twAnchor inc.agreed inc.proto + 2 * mslMs := by
  obtain ⟨own, reads₀, rows, notBefore, -⟩ := after.witness
  have acked : ourFinAcked inc.agreed inc.proto = true := by
    simp only [timeWait, Bool.and_eq_true] at waits; exact waits.1.2
  obtain ⟨at_, row, inc₀, active, four, -, same⟩ := row_after_fin reads₀ rows reads named member live acked
  have state : row.state = .TimeWait := by
    have said := (active.2.2.2.state_sync four).1
    rw [same.timeWait, waits] at said
    cases state : row.state <;> rw [state] at said <;> simp at said ⊢
  have exact_ := notBefore.time_wait_exact at_ row inc₀ active state
  rw [same.anchor] at exact_
  have := rows_ at_ row active.1 state
  have := exact_.1
  omega

/-- No connection in TIME-WAIT is past its two MSL. -/
theorem time_wait_not_over (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (after : TcpTopRel mem laws config key cookieKey deviceMtu s' l' h') {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l') cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l')) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (waits : timeWait inc.agreed inc.proto = true) :
    max s.clock.val (callTime now) < twAnchor inc.agreed inc.proto + 2 * mslMs := by
  have far : max s.clock.val (callTime now) < seq.FAR.val := by
    have clock := rel.clock_inv.clock_lt_far
    have := seq.FAR_val
    have := U64.max_eq
    unfold callTime
    omega
  refine time_wait_not_over_of_rows after reads named member live waits fun at_ row slot state => ?_
  by_cases putOff : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0
  · have open_ : row.state ≠ .Closed := by rw [state]; exact nofun
    rw [← (put_off_now rel run after.host_queue slot open_ putOff).1] at far ⊢
    rcases (after.host_queue.deferred_timers at_ row slot open_ putOff).closing state with before | ⟨never, -⟩
    · exact before
    · rw [never]; exact far
  · obtain ⟨-, wake, -⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet mem now rel run at_ row slot
      (fun deferred => putOff deferred.2)
    obtain ⟨_, -, -, notBefore, -⟩ := after.witness
    have wakes := notBefore.timers_wake_eq at_ row slot
    have past := wake far
    change _ < row.timers.wake.val at past
    omega

/-- Of a connection that was not the first to close, and has the peer's FIN, no FIN is acknowledged. -/
theorem fin_not_acknowledged (after : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (passive : activeClose inc.agreed inc.proto = false)
    (peer : (peerFinSeq inc.agreed inc.proto).isSome) : ourFinAcked inc.agreed inc.proto = false := by
  rw [← Bool.not_eq_true]
  intro acked
  obtain ⟨own, reads₀, rows, -⟩ := after.witness
  obtain ⟨at_, row, inc₀, active, four, acked₀, same⟩ :=
    row_after_fin reads₀ rows reads named member live acked
  obtain ⟨-, -, last, fin⟩ := active.2.2.2.state_sync four
  have last_ : lastAck inc₀.agreed inc₀.proto = true := by
    have sent : (ourFinSeq inc₀.proto).isSome = true := by
      cases sent : ourFinSeq inc₀.proto with
      | none => rw [ourFinAcked, sent] at acked₀; cases acked₀
      | some _ => rfl
    rw [lastAck, same.active, passive, same.peerFin, peer, sent]; rfl
  rw [last_] at last
  rw [acked₀] at fin
  cases state : row.state <;> rw [state] at last fin <;> simp at last fin

end TcpLayerLetGo
