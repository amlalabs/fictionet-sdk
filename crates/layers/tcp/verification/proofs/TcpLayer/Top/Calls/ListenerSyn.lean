import RfcFormTcpCalls.Sizes
import TcpLayer.Effect.Output.TickSynReceived
import TcpLayer.Effect.RowKept.Kept
import TcpLayer.Inv.TopInv.ActiveOfOpen
import TcpLayer.Lemmas.Close.Reopen.EvEndsOfMemOwn
import TcpLayer.Lemmas.Cookie.NoRebuiltKeyless
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.HandshakeStays.Closed
import TcpLayer.Lemmas.Late.HostCodeRead
import TcpLayer.Lemmas.ReceiveGives.InOneCall
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Top.Join.RowsKept

/-! # When the record of a listener has a new SYN

In a call the connection of a listener stays half open, and then its record has no new SYN (`untaken_while_open`). Or the
listener took the SYN in this call, and then its record has the SYN there (`taken_in_call`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpRowKept TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

/-- A connection in LISTEN took the SYN `rx`. -/
def TakenSyn {Message : Type} (rx : Rx) (x : Tagged Message) : Prop :=
  (∃ more, x.ev = .entry (.received rx more)) ∧ rx.seg.isInitialSyn = true ∧ rx.d.action = .process

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)} {h h' : List LayerEv} {i : Usize} {old row : conn.Conn Bf Rn}
  {inc : Inc Msg} {now : U64}

section Row

variable (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
  (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (state : row.incarnation.state = .SynReceived)
include rows active state

private theorem unsent_iff : ourSyns inc.proto = [] ↔ row.incarnation.send.max.val ≤ row.incarnation.send.iss.val := by
  have four : HasFourTuple row.state := by rw [show row.state = _ from state]; trivial
  have wf := (rows.1.slot_wf i row active.1).connected four
  have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
  refine ⟨fun none_ => Nat.le_of_not_lt fun past => ?_, fun (unsent : row.send.max.val ≤ row.send.iss.val) =>
    (active.2.2.2.unsent_syn_no_syns four (by omega)).1⟩
  exact nomatch (SendStream.iss_none_of_ourSyns_nil _ none_).symm.trans (active.2.2.2.snd_sync four past).1

/-- What the layer below put off of a row that has sent nothing is on its log. -/
private theorem put_off_since (unsent : row.incarnation.send.max.val ≤ row.incarnation.send.iss.val) (since : Nat) :
    (∃ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o ∧ o.time = since) ↔
      row.incarnation.retrans.first_handoff = .Deferred ∧ row.incarnation.retrans.retry_since.val = since := by
  have four : HasFourTuple row.state := by rw [show row.state = _ from state]; trivial
  have wf := (rows.1.slot_wf i row active.1).connected four
  have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
  have : row.send.max.val ≤ row.send.iss.val := unsent
  obtain ⟨put, none_⟩ := ((rows.2.records i row active.1).last inc active.2.2.1).1.handoff_sync four
    (UScalar.eq_of_val_eq (by omega))
  cases first : row.incarnation.retrans.first_handoff with
  | None => simp [none_ first]
  | Deferred => obtain ⟨o, origin, -, time, -⟩ := put first; simp [origin, time]

end Row

private theorem mem_rxs {record : List (Tagged Msg)} {x : Tagged Msg} {rx : Rx} {more : RecvMore} (inside : x ∈ record)
    (is : x.ev = .entry (.received rx more)) : rx ∈ rxs (proj (entries (record.map Tagged.ev))) := by
  refine List.mem_filterMap.mpr ⟨.received rx, List.mem_filterMap.mpr ⟨.received rx more, ?_, rfl⟩, rfl⟩
  exact TcpLayerTopCloseReopen.mem_entries_of_entry (is ▸ List.mem_map_of_mem (f := Tagged.ev) inside)

/-- The first SYN of the peer that a log processed. -/
theorem first_syn {Message : Type} {log : List (Entry Message)} (shape : ShapeOk log) {rx : Rx} (first : peerSyn (proj log) = some rx) :
    ∃ before more after, log = before ++ .received rx more :: after ∧ peerSyn (proj before) = none := by
  induction log using List.reverseRecOn with
  | nil => cases first
  | append_singleton log e ih =>
    have both : peerSyn (proj (log ++ [e])) = (peerSyn (proj log)).or (peerSyn (proj [e])) := by
      simp [peerSyn, rxs, proj, List.find?_append]
    cases was : peerSyn (proj log) with
    | some =>
      rw [both, was, Option.some_or] at first
      obtain ⟨before, more, after, rfl, unknown⟩ := ih (fun e inside => shape e (List.mem_append_left _ inside)) (was.trans first)
      exact ⟨before, more, after ++ [e], by simp, unknown⟩
    | none =>
      rw [both, was, Option.none_or] at first
      cases e with
      | received x more =>
        obtain rfl : rx = x := List.mem_singleton.mp (List.mem_of_find?_eq_some first)
        exact ⟨log, more, [], rfl, was⟩
      | wire v => cases v <;> first | exact (shape _ (List.mem_append_right _ (List.mem_singleton_self _))).elim | cases first
      | user _ call => cases call <;> cases first
      | _ => cases first

private theorem record_append (nm : Nat) :
    subLog nm (toHostLog (l ++ es)) = subLog nm (toHostLog l) ++ subLog nm (toHostLog es) := by
  rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append]

section Call

variable {config₀ : TcpHostConfig} (rel : TcpTopInvPlus mem laws config₀ key cookieKey deviceMtu s l h)
  (rel' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h')
  (prior : SlotSome mem s i old) (slot : SlotSome mem s' i row) (same : row.generation = old.generation)
  (named : slotRecordId i row ∈ names (toHostLog l))
  (sizes : SameFor (names (toHostLog l)) (tcpNamedConfigOf config₀.receive_bytes deviceMtu)
    (tcpNamedConfigOf config.receive_bytes deviceMtu))
include rel rel' prior slot same named sizes

/-- **A listener's connection that stays half open** takes no SYN in the call. -/
theorem untaken_while_open (state₀ : old.incarnation.state = .SynReceived) (state : row.incarnation.state = .SynReceived)
    (passive : row.incarnation.opened = .Passive) (stays : Stays default row old) {t : Nat}
    (times : ∀ e ∈ entries ((subLog (slotRecordId i row) (toHostLog es)).map Tagged.ev), (∀ tx more, e ≠ .sent tx more) → e.time = t)
    (quiet : ourSyns (proj (entries ((subLog (slotRecordId i row) (toHostLog es)).map Tagged.ev))) = [])
    (single : (rxs (proj (entries ((subLog (slotRecordId i row) (toHostLog es)).map Tagged.ev)))).length ≤ 1) :
    ∀ x ∈ subLog (slotRecordId i row) (toHostLog es), ∀ rx, ¬ TakenSyn rx x := by
  rintro x inside rx ⟨⟨more, is⟩, syn, process⟩
  have here : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same]
  have named' := toHostLog_append l es ▸ TcpLayerTopFrameToListen.mem_names_append.mpr (.inl named)
  obtain ⟨_, reads₀, rows₀, -⟩ := rel.witness
  obtain ⟨_, reads, rows, -⟩ := rel'.witness
  obtain ⟨c₀, active₀, -⟩ := active_of_open rows₀.1 prior (by rw [show old.state = _ from state₀]; nofun)
  obtain ⟨c, active, -⟩ := active_of_open rows.1 slot (by rw [show row.state = _ from state]; nofun)
  obtain ⟨number, lasts⟩ := stays passive (.inr state)
  have iss := congrArg (·.2.1) number
  have two := CodeRead.of_host rel'.only_logged rel'.opened reads rows.1 named'
  rw [record_append] at two
  have ack := no_syn_while_open (sizes.own named ▸ CodeRead.of_host rel.only_logged rel.opened reads₀ rows₀.1 named) two times
    quiet single (here ▸ active₀.2.2.1) active₀.2.2.2.not_ended (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ (active₀.2.2.2.phase_eq.trans (by
      unfold rowPhase; rw [show old.state = _ from state₀]))) active.2.2.1
    (begun_of_match active.2.2.2 active.2.1) (fun none_ => ?_) rx (mem_rxs inside is) process
  · simp [Segment.isInitialSyn, ack] at syn
  have unsent := (unsent_iff rows active state).mp none_
  have unsent₀ : old.incarnation.send.max.val ≤ old.incarnation.send.iss.val :=
    lasts.sent.trans (unsent.trans_eq (congrArg UScalar.val iss))
  refine ⟨(unsent_iff rows₀ active₀ state₀).mpr unsent₀, fun o origin => ?_⟩
  obtain ⟨put, since⟩ := (put_off_since rows₀ active₀ state₀ unsent₀ o.time).mp ⟨o, origin, rfl⟩
  have four : HasFourTuple row.state := by rw [show row.state = _ from state]; trivial
  have wf := (rows.1.slot_wf i row slot).connected four
  have := wf.una_le_next; have := wf.next_le_max
  have unsent : row.send.max.val ≤ row.send.iss.val := unsent
  have wf₀ := (rows₀.1.slot_wf i old prior).connected (by rw [show old.state = _ from state₀]; trivial)
  have := wf₀.iss_le_una
  have iss : row.send.iss.val = old.send.iss.val := congrArg UScalar.val iss
  obtain ⟨put', since'⟩ := ((((lasts.waits.resolve_left id).resolve_left id) (.inr state)).resolve_left (by
    rintro (acked | acked)
    · have acked : old.send.una.val < row.send.una.val := acked
      omega
    · have acked : row.send.iss.val < row.send.una.val := acked
      omega)).2 _ ⟨put, rfl⟩
  exact (put_off_since rows active state unsent o.time).mpr ⟨put', since' ▸ since⟩

/-- **A listener's connection that took its SYN in this call**: its record has the SYN there. -/
theorem taken_in_call (plain : cookieKey = none) (was : TcpEffect.MayListen now old)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s' cs (l ++ es))
    (active : ActiveRowInc deviceMtu mem laws s' cs (l ++ es) i row inc)
    (state : row.incarnation.state = .SynReceived) (unsent : row.incarnation.send.max = row.incarnation.send.iss)
    (first : row.incarnation.retrans.first_handoff = .None) :
    ourSyns inc.proto = [] ∧ ∃ rx, peerSyn inc.proto = some rx ∧ ∃ x ∈ subLog (slotRecordId i row) (toHostLog es), TakenSyn rx x := by
  have here : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same]
  have named' := toHostLog_append l es ▸ TcpLayerTopFrameToListen.mem_names_append.mpr (.inl named)
  obtain ⟨_, reads₀, rows₀, -⟩ := rel.witness
  have two := CodeRead.of_host rel'.only_logged rel'.opened reads rows.1 named'
  obtain ⟨k, atC⟩ := List.mem_iff_getElem?.mp (List.mem_of_getLast? active.2.2.1)
  obtain ⟨_, _, _, trace⟩ := two.reads.2.2.2.2.2.2.2.2 inc (List.mem_of_getElem? atC)
  have none_ := (unsent_iff rows active state).mpr (congrArg UScalar.val unsent).le
  have known := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ (active.2.2.2.phase_eq.trans (by
    unfold rowPhase; rw [show row.state = _ from state]))
  obtain ⟨rx, found⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨before, more, after, split, unknown⟩ := first_syn trace.1 found
  have own : .entry (.received rx more) ∈ inc.own := by
    have inside : .received rx more ∈ entries (inc.carried ++ inc.own) := split ▸ List.mem_append_right _ List.mem_cons_self
    rw [Uniq.entries_append] at inside
    obtain ⟨v, inside, of_⟩ := TcpLayerReceiveGives.mem_entries.mp ((List.mem_append.mp inside).resolve_left fun carried =>
      nomatch List.filterMap_eq_nil_iff.mp (carried_quiet two.reads two.stays two.cleanListen atC) _ carried)
    have : NoCookieKey cookieKey := ⟨plain⟩
    have whole := List.any_eq_false.mp (TcpLayerCookie.own_rebuilt_false_keyless reads named' (List.mem_of_getElem? atC)) v inside
    cases v <;> simp_all [entries, Ev.isRebuilt]
  have is : rx.seg.isSyn = true ∧ rx.d.action = .process := by simpa using List.find?_some found
  have initial : rx.seg.isInitialSyn = true := by
    refine TcpLayerReceiveGives.initial_of_processed (split ▸ trace) ?_ is.2
    have events : inc.proto = proj before ++ proj (.received rx more :: after) := (congrArg proj split).trans (Uniq.proj_append _ _)
    rw [events, Uniq.ourSyns_append] at none_
    simp [Uniq.isStartPhase, unknown, (List.append_eq_nil_iff.mp none_).1]
  refine ⟨none_, rx, found, ?_⟩
  by_contra new
  rw [record_append] at two
  obtain ⟨c₀, last₀, live₀, known₀, ⟨rest, whole⟩, put⟩ := open_before
    (sizes.own named ▸ CodeRead.of_host rel.only_logged rel.opened reads₀ rows₀.1 named) two active.2.2.1
    active.2.2.2.not_ended own (List.mem_singleton_self _) is fun late =>
      new (let ⟨x, inside, same⟩ := List.mem_map.mp late; ⟨x, inside, ⟨more, same⟩, initial, is.2⟩)
  -- The row was its row.
  obtain ⟨j, row₀, slot₀, open₀, id₀, matched₀⟩ : ActiveRowOwns deviceMtu mem laws s l (slotRecordId i row) c₀ := by
    by_contra other
    exact Bool.false_ne_true (live₀.symm.trans (rows₀.1.closed_inc_ended _ named c₀ (List.mem_of_getLast? last₀) other).1)
  obtain rfl : j = i := congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj id₀)
  obtain rfl := SlotSome.unique prior slot₀
  have active₀ : ActiveRowInc deviceMtu mem laws s _ l j old c₀ := ⟨slot₀, open₀, id₀ ▸ last₀, id₀ ▸ matched₀⟩
  rcases was with listens | ⟨state₀, reached, put₀⟩
  · simp [(matched₀.listen_sync listens).2.2.1, peerSyn, rxs] at known₀
  have none₀ : ourSyns c₀.proto = [] := by
    rw [← whole, Uniq.ourSyns_append] at none_
    exact (List.append_eq_nil_iff.mp none_).1
  have unsent₀ := (unsent_iff rows₀ active₀ state₀).mp none₀
  have deferred : old.incarnation.retrans.first_handoff = .Deferred := by
    refine put₀.elim id fun free => ?_
    have four : HasFourTuple old.state := by rw [show old.state = _ from state₀]; trivial
    have wf := (rows₀.1.slot_wf j old prior).connected four
    have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
    have unsent₀ : old.send.max.val ≤ old.send.iss.val := unsent₀
    have same : old.send.max = old.send.una := UScalar.eq_of_val_eq (by omega)
    refine (((rows₀.2.records j old prior).last c₀ active₀.2.2.1).1.deferred_origin four).unheld_deferred
      (by rw [show old.state = _ from state₀]; nofun) (by rw [show old.state = _ from state₀]; nofun)
      (by rw [show old.state = _ from state₀]; nofun) same.symm (fun far => ?_)
        (by simpa [show old.incarnation.send.max = _ from same] using free)
    rw [show old.incarnation.timers.retransmit = _ from far, TcpLayerTier1.reached_eq_ne_far] at reached
    simp at reached
  obtain ⟨o, origin, -⟩ := (put_off_since rows₀ active₀ state₀ unsent₀ _).mpr ⟨deferred, rfl⟩
  obtain ⟨o', origin', -⟩ := origin_of_put_off (SendStream.iss_none_of_ourSyns_nil _ none_) trace.2.1 active.2.2.2.not_ended
    (put _ _ _ (origin_logged (SendStream.iss_none_of_ourSyns_nil _ none₀) origin))
  exact nomatch first.symm.trans ((put_off_since rows active state (congrArg UScalar.val unsent).le _).mp ⟨o', origin', rfl⟩).1

end Call

end TcpTop
