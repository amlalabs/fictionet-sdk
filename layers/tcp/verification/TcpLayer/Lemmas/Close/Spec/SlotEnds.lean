import TcpLayer.Lemmas.Close.Spec.Unread
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec

/-! # `RowEnd` of a slot's row that a step closes

`rowEnd_of_slot_deleted` and `rowEnd_of_slot_reset` give the clause of a CLOSED row from the
slot before the step. The step gives the log it appends and the parts of the row the clause
reads. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersTickCloseEnd

set_option autoImplicit false

namespace TcpLayerTopCloseRowEnd

/-- The application's CLOSE ends nothing by itself. -/
theorem ended_snoc_closeRequested {p : List Event} {t : Nat} (live : ended p = false) :
    ended (p ++ [.closeRequested t]) = false := by
  unfold ended at live ⊢
  rw [withPrefix_snoc_inv, List.any_append, live]
  rfl

/-- A segment of ours ends nothing while no RST is owed for a close. -/
theorem ended_snoc_sent {p : List Event} {x : Tx} (live : ended p = false)
    (quiet : awaitingRstClose p = false) : ended (p ++ [.sent x]) = false := by
  unfold ended at live ⊢
  rw [withPrefix_snoc_inv, List.any_append, live]
  simp [quiet]

/-- Our SYN is not acknowledged while none was sent. -/
theorem synAcked_of_iss_none (a : Agreed) (p : List Event) :
    (sndState a p).iss = none → (sndState a p).synAcked = false := by
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    have step : sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) := by
      unfold sndState
      rw [withPrefix_snoc_inv, List.foldl_append]
      rfl
    rw [step]
    intro none_
    cases before : (sndState a p).iss with
    | none =>
      have old := ih before
      unfold sndStep at none_ ⊢
      cases e with
      | sent x =>
        dsimp only at none_ ⊢
        split at none_ <;> rename_i form
        · simp_all
        · by_cases syn : x.seg.isSyn = true <;> simp_all
      | received r => dsimp only; split <;> simp_all
      | _ => simp_all
    | some iss =>
      exfalso
      unfold sndStep at none_
      cases e with
      | sent x =>
        dsimp only at none_
        split at none_
        · simp_all
        · split at none_ <;> simp_all
      | received r =>
        dsimp only at none_
        split at none_
        · simp_all
        · split at none_ <;> simp_all
      | _ => simp_all

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {slot : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc' : Inc Msg} {es : List (Entry Msg)}

/-- While ISS < SND.MAX the row's SND.UNA says whether our SYN is acknowledged; before that no
SYN was sent. -/
theorem acked_of_match {nm : Nat}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (connected : HasFourTuple row.state) (reached : row.send.iss.val ≤ row.send.max.val)
    (within : row.send.una.val ≤ row.send.max.val) :
    (sndState inc.agreed inc.proto).synAcked = decide (row.send.iss.val < row.send.una.val) := by
  by_cases sent : row.send.iss.val < row.send.max.val
  · exact (hm.snd_sync connected sent).2.2.2.1
  · rw [synAcked_of_iss_none _ _ (TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil _ _
      (hm.unsent_syn_no_syns connected (by omega)).1), decide_eq_false (by omega)]

/-- The same from the slot's invariant. -/
theorem acked_of_slot (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s slot row) (connected : HasFourTuple row.state) {nm : Nat}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) :
    (sndState inc.agreed inc.proto).synAcked = decide (row.send.iss.val < row.send.una.val) := by
  have bounds := (rows.slot_wf slot row present).connected connected
  have within := Nat.le_trans bounds.una_le_next bounds.next_le_max
  exact acked_of_match hm connected (Nat.le_trans bounds.iss_le_una within) within

/-- What the log says of a RECEIVE before the end holds after entries that refuse none. -/
theorem untold_of_slot
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (member : inc ∈ cs (slotRecordId slot row))
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (log : entries inc'.log = entries inc.log ++ es)
    (silent : ∀ t d e, Entry.refused t (.receive d) e ∉ es) :
    ∀ t d e, Entry.refused t (.receive d) e ∈ entries inc'.log → e.isEnd = false := by
  obtain ⟨net, _, _, trace⟩ := (reads.1 _ hm.in_names).2.2.2.2.2.2.2.2 inc member
  intro t d e listed
  rw [log, List.mem_append] at listed
  rcases listed with before | after
  · exact no_end_told (EndpointTraceUntimed.refused trace) hm.not_ended before
  · exact (silent t d e after).elim

/-- A row of the same generation has the same name. -/
theorem recordId_same (generation : row'.generation = row.generation) :
    slotRecordId slot row' = slotRecordId slot row := by
  unfold slotRecordId
  rw [generation]

/-- An open row has a name an OPEN gave. -/
theorem numbered_of_slot
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s slot row) (open_ : row.state ≠ .Closed)
    (generation : row'.generation = row.generation) : row'.generation ≠ 0#u64 := by
  have positive : 0 < row.generation.val := by
    have wf := rows.slot_wf slot row present
    by_cases listening : row.state = .Listen
    · obtain ⟨_, _, _, _, positive⟩ := wf.listener listening
      exact positive
    · have four : HasFourTuple row.state := by
        cases state : row.state <;>
          first | exact absurd state open_ | exact absurd state listening | trivial
      obtain ⟨_, _, _, positive⟩ := (wf.connected four).matched
      exact positive
  rw [generation]
  intro zero
  rw [zero] at positive
  exact absurd positive (by decide)

/-- The deletion `cause` closes the slot's row (`rowEnd_of_deleted`). -/
theorem rowEnd_of_slot_deleted
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s slot row) (open_ : row.state ≠ .Closed)
    (record : cs (slotRecordId slot row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    {p : List Event} {t : Nat} {cause : CloseCause} (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es)
    (live : ended p = false) (proto : inc'.proto = p ++ [.closed t cause]) (last : LastEvent es)
    (local_ : ∀ e ∈ proj es, ∀ x, e ≠ .received x) (ungiven : receivedStream es = [])
    (silent : ∀ t d e, Entry.refused t (.receive d) e ∉ es)
    (quiet : es.any Entry.discards = false)
    (buffer : row'.recv_buffer = row.recv_buffer)
    (fin : row'.incarnation.recv.fin = row.incarnation.recv.fin)
    (orphaned : row'.orphaned = row.orphaned)
    (generation : row'.generation = row.generation)
    (notListen : cause ≠ .toListenTimeout) (notPassive : cause ≠ .hardIcmp true)
    (why : match row'.incarnation.ended with
      | some e => ∃ e', endError e = some e' ∧ (tellsEnd cause e' = true ∨
          (cause = .abort ∧ e' = if (sndState inc.agreed p).synAcked then .connectionReset else .connectionRefused))
      | none => cause ≠ .timeout ∧ cause ≠ .abort ∧ ∀ b, cause ≠ .hardIcmp b)
    (start : inc'.start = inc.start := by rfl) :
    RowEnd (bufLaw laws) row' (init ++ [inc']) := by
  have member : inc ∈ cs (slotRecordId slot row) := by rw [record]; simp
  exact rowEnd_of_deleted hm open_ (unread_of_slot reads rows present open_ member hm) buffer fin orphaned
    (TcpLayerTopDataRecv.SameReceived.of_local agreed log local_ ungiven) agreed log live proto last quiet
    (untold_of_slot reads member hm log silent) notListen notPassive why
    (numbered_of_slot rows present open_ generation) start

/-- The peer's reset closes the slot's row (`rowEnd_of_reset`), with entries of this side
after it. -/
theorem rowEnd_of_slot_reset
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s slot row) (connected : HasFourTuple row.state)
    (record : cs (slotRecordId slot row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    {x : Rx} {m : RecvMore} (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (action : x.d.action = .reset) (after : proj es = []) (rest : es.all entryAfterEnd = true)
    (queued : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (ungiven : receivedStream es = []) (silent : ∀ t d e, Entry.refused t (.receive d) e ∉ es)
    (quiet : es.any Entry.discards = false)
    (buffer : row'.recv_buffer = row.recv_buffer)
    (fin : row'.incarnation.recv.fin = row.incarnation.recv.fin)
    (orphaned : row'.orphaned = row.orphaned)
    (generation : row'.generation = row.generation)
    (ended' : row'.incarnation.ended = some (TcpLayerReset.endReason row))
    (start : inc'.start = inc.start := by rfl) :
    RowEnd (bufLaw laws) row' (init ++ [inc']) := by
  have member : inc ∈ cs (slotRecordId slot row) := by rw [record]; simp
  have open_ : row.state ≠ .Closed := fun closed => by rw [closed] at connected; exact connected
  have proto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ _
    rw [log, show entries inc.log ++ .received x m :: es = entries inc.log ++ ([.received x m] ++ es)
      from rfl]
    unfold proj at after ⊢
    rw [List.filterMap_append, List.filterMap_append, after]
    simp [Entry.event?]
  exact rowEnd_of_reset hm open_ (unread_of_slot reads rows present open_ member hm) buffer fin orphaned
    ended' (TcpLayerTopDataRecv.SameReceived.of_nonProcess agreed log (by rw [action]; decide) queued
      (by rw [after]; simp) ungiven) agreed log proto action
    ⟨[], _, es, rfl, rfl, rest⟩ (by simpa [Entry.discards] using quiet)
    (untold_of_slot reads member hm log (fun t d e listed => by
      rcases List.mem_cons.mp listed with same | later
      · cases same
      · exact silent t d e later))
    (acked_of_slot rows present connected hm)
    (numbered_of_slot rows present open_ generation) start

end

#print axioms rowEnd_of_slot_deleted
#print axioms rowEnd_of_slot_reset
end TcpLayerTopCloseRowEnd
