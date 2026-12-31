import StackProofs.Top.Glue.PollNetTraceSawOne
import StackProofs.Top.Glue.PollNetTraceSettingsCopied
import StackProofs.Top.Glue.PollPublicPollJoinSocketsCopy
import StackProofs.Top.Glue.PollNetTraceUdpSaw
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressFrame
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryHead
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryCheck
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressKept
import StackProofs.Top.Glue.PollPublicUdpCheckedBindShadow
import StackProofs.Top.Glue.PollPublicUdpCheckedBindStandingRooms
import StackProofs.Top.Glue.PollPublicUdpCheckedBindQueue
import StackProofs.Top.Glue.PollPublicUdpCheckedBindEphemeral
import StackProofs.Top.Glue.PollPublicUdpLifecycleNamed
import StackProofs.Top.Glue.PollNetTraceUdpRooms
import StackProofs.Top.Glue.PollNetTraceUdpBindOrdinal
import UdpLayer.Step.BindAt
import UdpLayer.Top.BindMoves
import UdpLayer.Top.SizesKept

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports (BindOutcome BindRequest)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section BindShadow

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "RowsOf" => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Compare the actual selected bind with a queue-free ordinary run, hiding an
external owed report only in the ordinary reading. -/
private theorem public_bind_shadow_step {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (RowsOf mem))
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {facts : Udp.Host.Facts} {c : Cfg} (rules : LayerFactsOf c facts) {before after : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (body : PublicSourceBody mem c before q ups n tagged entries refusal)
    {slot : Usize} {sock : Socket U P}
    (read : (RowsOf mem).row before.rows slot = ok (some sock)) (free : UdpLayerSim.Unbound mem sock)
    {req : BindRequest} {answer : BindOutcome} (out : Slice U8)
    (ran : Udp.bind_at mem before slot req = ok (answer, after)) :
    ∃ shadow next g,
      next = { publicSourceOrdinaryState refusal after with rows := next.rows } ∧
      SameNonTxRows mem n after.rows next.rows ∧
      BindStep mem facts c { publicSourceOrdinaryState refusal before with rows := shadow }
        { q.udp with sending := [] } ups n g req out
        (some (.Bound answer (boundHandle slot answer))) next := by
  have inside : slot.val < n.val := by
    by_contra past
    exact nomatch Library.ok_inj (read.symm.trans (rows.past _ _ _ body.count (Nat.le_of_not_lt past)))
  obtain ⟨ordinary, reads⟩ := body.toNonTx
  have beforeRows := publicSourceOrdinaryState_rows refusal before
  have afterRows := publicSourceOrdinaryState_rows refusal after
  rw [← beforeRows] at reads
  obtain ⟨shadow, initialRows, sim⟩ := ordinary.toEmptyTxSim rows reads
  have read' : (RowsOf mem).row (publicSourceOrdinaryState refusal before).rows slot = ok (some sock) :=
    by rw [beforeRows]; exact read
  obtain ⟨sock', found, agreement⟩ := initialRows.row_some_of_left rows inside read'
  obtain ⟨g, view⟩ := sim.rows
  obtain ⟨answer', next, native⟩ :=
    bind_at_sim_from_rows mem rules metaLaw rows sim.config.cfg_ok sim view
      ⟨sock', found, unbound_nonTx agreement free⟩ req out
  have normalized : Udp.bind_at mem (publicSourceOrdinaryState refusal before) slot req =
      ok (answer, publicSourceOrdinaryState refusal after) := by
    cases refusal with
    | none => exact ran
    | some refusal =>
      have frame := bind_at_frame rows ran
      have reportAt : after.send_error_at = before.send_error_at := by rw [frame.fields]
      simpa only [publicSourceOrdinaryState, reportAt] using
        udp_bind_at_with_report ran none before.send_error_at
  have paired := udp_bind_at_sameNonTx rows initialRows normalized native.returns
  refine ⟨shadow, next, g, paired.fields, ?_, ?_⟩
  · simpa only [afterRows] using paired.rows
  · rw [← paired.answer]
    exact native.after

/-- Attach the bind event to the existing UDP run and boundary history, using
the actual returned native outcome and counting a draw even on exhaustion. -/
private theorem public_bind_model_step {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (RowsOf mem))
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (facts : LayerFactsOf c₀ facts₀)
    {before after : UdpState} {q : RunWithConfig} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n before l h q tagged entries refusal)
    {slot : Usize} {sock : Socket U P}
    (read : (RowsOf mem).row before.rows slot = ok (some sock)) (free : UdpLayerSim.Unbound mem sock)
    {req : BindRequest} {answer : BindOutcome} (out : Slice U8)
    (ran : Udp.bind_at mem before slot req = ok (answer, after)) :
    ∃ place reply udp',
      let event := bindTold (cfgWithLive c₀ q.live) q.res.udp req place reply
      Udp.Host.ResolutionEvent.step (effectiveConfigFacts facts₀ c₀ q.live) q.res
        (.ordinary event) { q.res with udp := udp' } ∧
      udp'.sending = q.res.udp.sending ∧
      Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
        (l ++ [.configured (.pull (.base (.ordinary event)))]) { q with res := { q.res with udp := udp' } } ∧
      PublicUdpKept facts₀ c₀
        (l ++ [.configured (.pull (.base (.ordinary event)))])
        (h ++ (selectedBindItems slot req answer out).map PublicUdpHistoryItem.layerEvent) ∧
      UdpNonTxBody mem (cfgWithLive c₀ q.live) (publicSourceOrdinaryState refusal after) udp'
        (publicUdpPortHistory (h ++ (selectedBindItems slot req answer out).map PublicUdpHistoryItem.layerEvent)) n := by
  let currentFacts := effectiveConfigFacts facts₀ c₀ q.live
  have grounds := layerFactsOf_effective facts q.live
  obtain ⟨shadow, next, g, fields, agreement, bind⟩ := public_bind_shadow_step rows metaLaw grounds st.body read free out ran
  obtain ⟨place, reply, bound, resStep, below, above, up, down, sim⟩ := bind.moves grounds st.body.agrees
  let event := bindTold (cfgWithLive c₀ q.live) q.res.udp req place reply
  let udp' : Udp.Host.Run := { bound with sending := q.res.udp.sending }
  have runs := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary event))))
      { q with res := { q.res with udp := udp' } } from ⟨rfl, resStep⟩)
  refine ⟨place, reply, udp', resStep, rfl, runs, ?_, ?_⟩
  · refine publicUdp_append_base_events (events := [.ordinary event]) (step := selectedBindItems slot req answer out)
      st.kept ⟨_, runs⟩ ?_ ?_ ?_ ?_
    · rw [List.flatMap_singleton]; exact congrArg (List.map Sum.inl) below
    · rw [List.flatMap_singleton, show (Udp.Host.ResolutionEvent.ordinary event).above = _ from above]
      change [_] = [udpPullReading.above (ups (publicUdpLayerItems h)) (.call (.inl (.Bind req, out)))]
      rw [udpPullReading_above_call_inl]; rfl
    · rw [List.flatMap_singleton, List.forall₂_map_right_iff]
      obtain ⟨_, _, answered, rest, is⟩ := List.forall₂_cons_left_iff.mp up
      cases rest
      rw [show (Udp.Host.ResolutionEvent.ordinary event).up = _ from is]
      exact .cons ((udpReading_up_iff (.answer (_, _)) _).2 answered) .nil
    · rw [List.flatMap_singleton, show (Udp.Host.ResolutionEvent.ordinary event).down = [] from down]
      exact .nil
  · rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, ← publicUdpPortHistory_eq]
    have shadowRows := publicSourceOrdinaryState_rows refusal after
    have ordinaryRows : SameNonTxRows mem n (publicSourceOrdinaryState refusal after).rows next.rows := by
      rw [shadowRows]; exact agreement
    refine (UdpNonTxBody.of_sim sim).with_state (sending := q.res.udp.sending) rows ordinaryRows.symm ?_
    rw [fields]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bind_row_checks_true {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (RowsOf mem))
    {c : Cfg} {before after : UdpState}
    (reads : UdpEffect.ReadsAs mem.AddressListInst before.addresses c.addrs)
    (source4 : before.source4 = c.s4) (source6 : before.source6 = c.s6)
    {slot : Usize} {req : BindRequest} {port : fictionet_interface_datagrams_with_ports.ReceivePort}
    (run : BindRowRun mem before slot req (.Bound port) after)
    {row : Socket U P} (written : (RowsOf mem).row after.rows slot = ok (some row)) :
    UdpRowChecksTrue c row := by
  cases run with
  | @wrote put old bound checked _ access bind check =>
    have readback := (rows.law.write before.rows slot old put access checked).rows slot
    rw [ite_eq_left rfl] at readback
    obtain rfl := Option.some.inj (Library.ok_inj (readback.symm.trans written))
    have nonzero : req.port ≠ 0#u16 := by
      intro zero
      simp only [Socket.bind, zero, ↓reduceIte] at bind
      cases Library.ok_inj bind
    rw [socket_bind_bound _ _ _ _ _ _ nonzero] at bind
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj bind)
    exact socketCheckSource_checks reads (fun acquiring => by cases acquiring) source4 source6 check

private theorem bind_at_checks_true {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (RowsOf mem))
    {c : Cfg} {before after : UdpState}
    (reads : UdpEffect.ReadsAs mem.AddressListInst before.addresses c.addrs)
    (source4 : before.source4 = c.s4) (source6 : before.source6 = c.s6)
    {slot : Usize} {req : BindRequest} {port : fictionet_interface_datagrams_with_ports.ReceivePort}
    (run : Udp.bind_at mem before slot req = ok (.Bound port, after))
    {row : Socket U P} (written : (RowsOf mem).row after.rows slot = ok (some row)) :
    UdpRowChecksTrue c row := by
  cases (bind_at_effect mem _ _ _ _ _).mp run with
  | named _ _ _ _ _ write => exact bind_row_checks_true rows reads source4 source6 write written
  | drawn _ _ _ _ _ _ write =>
    exact bind_row_checks_true (before := drewPort before) rows reads source4 source6 write written

/-- Transfer the returned host state first and then recheck only the selected
send queue. The intermediate row uses the original transmit queue and the
returned receive port and receive queue. -/
private theorem public_bind_source_queue {mem : memory.Memory UM U P Rows Addr}
    (rowStorage : Machines.Storage.RowsLawful (RowsOf mem))
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloadLaw : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    {c : Cfg} {before after : UdpState} {q : Udp.Host.RunWithResolution} {udp' : Udp.Host.Run}
    {ups ups' : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (body : PublicSourceBody mem c before q ups n tagged entries refusal)
    (table : UdpNonTxBody mem c (publicSourceOrdinaryState refusal after) udp' ups' n)
    (sending : udp'.sending = q.udp.sending)
    (octets : udp'.sockets.map (·.octets) = q.udp.sockets.map (·.octets)) {slot : Usize} {sock : Socket U P} (inside : slot.val < n.val)
    (read : (RowsOf mem).row before.rows slot = ok (some sock))
    {req : BindRequest} {port : fictionet_interface_datagrams_with_ports.ReceivePort}
    (ran : Udp.bind_at mem before slot req = ok (.Bound port, after)) :
    PublicSourceBody mem c after { q with udp := udp' } ups' n tagged
      (entries.map (.onRow slot (·.rechecked c.s4 c.s6 c.addrs))) refusal := by
  have rows := udpRowsOkOfLawful rowStorage
  obtain ⟨es, met, pay, queue⟩ := (body.fifo slot sock inside read).tx
  obtain ⟨_, row, es', met', written, _, _, _, _, _, _, _, _, _, _, _, view', checked⟩ :=
    udp_bind_at_selected_queue_rechecked mem metaLaw rows read queue.view body.config.addresses ran
  have fields := bind_at_frame rows ran
  have error : after.send_error = before.send_error ∧ after.send_error_at = before.send_error_at := by
    rw [fields.fields]; exact ⟨rfl, rfl⟩
  obtain ⟨_, put, access⟩ := rows.law.agree after.rows slot
  obtain rfl := Library.ok_inj (access.row.symm.trans written)
  let prior : Socket U P := { row with tx := sock.tx }
  let mid : UdpState := { after with rows := put (some prior) }
  have swapped := rows.law.write after.rows slot row put access.row_mut prior
  have selected : (RowsOf mem).row mid.rows slot = ok (some prior) :=
    (swapped.rows slot).trans (ite_eq_left rfl)
  have others (i : Usize) (apart : i ≠ slot) :
      (RowsOf mem).row mid.rows i = (RowsOf mem).row after.rows i :=
    (swapped.rows i).trans (ite_eq_right apart)
  have aligned : SameNonTxRows mem n (publicSourceOrdinaryState refusal after).rows
      (publicSourceOrdinaryState refusal mid).rows := by
    rw [publicSourceOrdinaryState_rows, publicSourceOrdinaryState_rows]
    have count : (RowsOf mem).count after.rows = ok n := by
      rw [← publicSourceOrdinaryState_rows refusal after]; exact table.count
    refine ⟨count, swapped.count.trans count, fun i _ => ?_, fun i a b _ first second => ?_⟩
    · by_cases here : i = slot
      · subst i
        simp [written, selected]
      · rw [others i here]
    · by_cases here : i = slot
      · subst i
        obtain rfl := Option.some.inj (Library.ok_inj (written.symm.trans first))
        obtain rfl := Option.some.inj (Library.ok_inj (selected.symm.trans second))
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain rfl := Option.some.inj (Library.ok_inj (first.symm.trans ((others i here).symm.trans second)))
        exact NonTxEq.refl _
  have midTable := table.with_state (sending := udp'.sending) rows aligned
    (by cases refusal <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have midTx : SameSendQueues mem before.rows mid.rows := by
    intro i
    by_cases here : i = slot
    · subst i; exact .inr ⟨sock, prior, read, selected, rfl⟩
    · have unchanged := (others i here).trans (fields.others i here)
      rcases SameSendQueues.refl rows before.rows i with ⟨absent, _⟩ | ⟨o, _, there, _, _⟩
      · exact .inl ⟨absent, unchanged.trans absent⟩
      · exact .inr ⟨o, o, there, unchanged.trans there, rfl⟩
  have midBody :=
    body.with_nonTx (show UdpNonTxBody mem c (publicSourceOrdinaryState refusal mid) udp' ups' n from midTable)
      midTx sending octets error
  have size : SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx row.tx := by
    obtain ⟨_, now, sizes⟩ := (bind_at_sizes metaLaw payloadLaw rowStorage ran).some_ slot sock read
    cases Library.ok_inj (now.symm.trans written)
    exact sizes.tx
  have writeback : UdpSendRowWritten mem mid after slot prior row :=
    ⟨⟨rfl, swapped.count.symm, selected, written, fun i apart => (others i apart).symm⟩,
      rfl, rfl, rfl, rfl, rfl, size⟩
  rw [body.config.source4, body.config.source6] at checked
  exact midBody.row_rechecked inside writeback queue.view view' checked

/-- An entered bind can change only the one Named row and its port draw. -/
private theorem public_bind_occupied {UE : Type}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before : sockets.udp.UdpSockets UM UE U P Rows Addr} {after : UdpState}
    {n slot : Usize} (table : UdpSocketOccupiedTable udp before n)
    {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64)
    (lookup : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (frame : BindFrame (udpMemOf udp) before.udp after slot) :
    UdpSocketOccupiedTable udp { before with udp := after } n := by
  obtain ⟨slots, named, readNamed, _, _, namedAt, namedState, _⟩ := table.named_of_lookup minted lookup
  obtain ⟨entries, read, length, count, all⟩ := table.backing
  obtain rfl := Library.ok_inj (readNamed.symm.trans read)
  have other {i : Usize} {entry} (present : slots[i]? = some entry) (unnamed : entry.state ≠ .Named) : i ≠ slot := by
    rintro rfl
    exact unnamed (Option.some.inj (namedAt.symm.trans present) ▸ namedState)
  refine ⟨frame.count.trans table.rowCount, ⟨slots, read, length, count, fun i entry inside present => ?_⟩, table.few,
    table.leaving, fun found readFound i entry present unnamed row now => ?_⟩
  · have before_ := all i entry inside present
    cases state : entry.state with
    | Named | Leaving => simpa only [state] using before_
    | Free =>
      rw [state] at before_
      exact ⟨before_.1, fun row found => before_.2 row
        ((frame.others i (other present (by simp [state]))).symm.trans found)⟩
  · cases Library.ok_inj (read.symm.trans readFound)
    exact table.unbound slots read i entry present unnamed row ((frame.others i (other present unnamed)).symm.trans now)

private theorem public_bind_source_state {mem : memory.Memory UM U P Rows Addr}
    (rowStorage : Machines.Storage.RowsLawful (RowsOf mem))
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloadLaw : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (facts : LayerFactsOf c₀ facts₀)
    {before after : UdpState} {q : RunWithConfig} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n before l h q tagged entries refusal)
    {slot : Usize} {sock : Socket U P}
    (read : (RowsOf mem).row before.rows slot = ok (some sock)) (free : UdpLayerSim.Unbound mem sock)
    {req : BindRequest} {answer : BindOutcome} (out : Slice U8)
    (ran : Udp.bind_at mem before slot req = ok (answer, after))
    (refused : ∀ why, answer = .Refused why → after.rows = before.rows) :
    ∃ place reply afterModel,
      PublicSourceState mem c₀ facts₀ n after
        (l ++ [.configured (.pull (.base (.ordinary (bindTold (cfgWithLive c₀ q.live) q.res.udp req place reply))))])
        (h ++ (selectedBindItems slot req answer out).map PublicUdpHistoryItem.layerEvent)
        afterModel tagged (bindSourceEntries (cfgWithLive c₀ q.live) slot answer entries) refusal := by
  have rows := udpRowsOkOfLawful rowStorage
  obtain ⟨place, reply, udp', step, sends, runs, kept, table⟩ :=
    public_bind_model_step rows metaLaw facts st read free out ran
  have frame := bind_at_frame rows ran
  have error : after.send_error = before.send_error ∧ after.send_error_at = before.send_error_at := by
    rw [frame.fields]; exact ⟨rfl, rfl⟩
  refine ⟨place, reply, { q with res := { q.res with udp := udp' } }, runs, kept,
    ?_,
    fun empty => (st.slotSound (error.1.symm.trans empty)).ordinary step
      (fun _ impossible => by cases reply <;> cases impossible),
    fun empty e he hop failed =>
      have ⟨old, queued, was⟩ : ∃ old ∈ entries, old.wait = .failed hop := by
        cases answer with
        | Bound => exact NoNewFailure.rechecked entries slot _ _ _ e he hop failed
        | Refused => exact ⟨e, he, failed⟩
      st.lookupSound (error.1.symm.trans empty) old queued hop was, ?_⟩
  · cases answer with
    | Bound port =>
      have inside : slot.val < n.val := by
        by_contra past
        exact nomatch Library.ok_inj (read.symm.trans (rows.past _ _ _ st.body.count (Nat.le_of_not_lt past)))
      exact public_bind_source_queue rowStorage metaLaw payloadLaw st.body table sends (octets_of_base (after := { q.res with udp := udp' }) step) inside read ran
    | Refused why =>
      have unchanged := refused why rfl
      exact st.body.with_nonTx table (by rw [unchanged]; exact SameSendQueues.refl rows before.rows)
        sends (octets_of_base (after := { q.res with udp := udp' }) step) error
  · intro i row written
    by_cases selected : i = slot
    · subst i
      cases answer with
      | Bound _ =>
        exact bind_at_checks_true rows st.body.config.addresses st.body.config.source4
          st.body.config.source6 ran written
      | Refused why =>
        exact st.checks slot row (by rw [refused why rfl] at written; exact written)
    · exact st.checks i row ((frame.others i selected).symm.trans written)

end BindShadow

private theorem selectedBindItems_host (slot : Usize) (req : BindRequest) (answer : BindOutcome) (out : Slice U8) :
    UdpHostItems (selectedBindItems slot req answer out) := by
  intro item member
  rcases List.mem_pair.mp member with rfl | rfl
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

private theorem selectedBindItems_quiet (slot : Usize) (req : BindRequest) (answer : BindOutcome) (out : Slice U8) :
    UdpFinishNothing (selectedBindItems slot req answer out) := by
  intro item member
  rcases List.mem_pair.mp member with rfl | rfl <;> rfl

/-- A host-only UDP bind appends only its call and answer. The returned model
may update a source check but keeps the same accepted datagram at that index. -/
private theorem public_bind_valid {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {next : p.UdpTable}
    {run : List RetainedUdpEvent} {items : List UdpPullHistoryItem}
    (host : UdpHostItems items) {history : PublicSourceHistory} {accepted : List PublicUdpOrdinalEntry}
    (runEq : history.ordinary = model.udp.ordinary ++ run)
    (logEq : history.log = model.udp.log ++ items.map (fun item => .model (PublicUdpHistoryItem.layerEvent item)))
    (ledgerKept : UdpLedgerKept model.accepted accepted)
    (udp : PublicUdpReached p { before.sockets with udp := next } { model with udp := history, accepted := accepted })
    (terminal : ∀ {past}, UdpEndsRead model.accepted model.ended past →
      UdpEndsRead accepted model.ended (past ++ items.map PublicUdpHistoryItem.layerEvent))
    (sizes : udpSizes next.udp = udpSizes before.sockets.udp.udp) :
    model.Follows (udpRanSeen run items) { model with udp := history, accepted } ∧
      PublicStepsMade p [] model (udpRanSeen run items) { model with udp := history, accepted } ∧
      PublicReached p (before.withUdp next) { model with udp := history, accepted } := by
  have grows : model.accepted.map (·.accepted) <+: accepted.map (·.accepted) := by
    obtain ⟨_, _, _, was⟩ := reached.udp.aligned
    obtain ⟨_, _, _, is_⟩ := udp.aligned
    have now : accepted.map (·.accepted) = history.log.sends := is_.sends
    rw [was.sends, now, logEq, PublicUdpLog.sends_append]
    exact List.prefix_append ..
  obtain ⟨linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, -⟩ := udpRan_seen_others (p := p) run items
  have follows : model.Follows (udpRanSeen run items) { model with udp := history, accepted } := by
    obtain ⟨udpSteps, udps⟩ := udpRan_seen_udp (p := p) run items
    constructor <;> try first | exact ledgerKept | exact UdpRowsMade.same
    all_goals simp only [linkSteps, links, ipSteps, ips, tcpSteps, tcps, ends, udpSteps, udps, List.append_nil,
      runEq, logEq]
  refine ⟨follows, .none follows (.same rfl) rfl (.same rfl) rfl grows links,
    reached.of_same_link rfl rfl rfl { reached.lower with } reached.tcp udp ?_
      (reached.synced.imp_left (·.withUdp sizes))⟩
  · obtain ⟨lower, ip, tcp, _, stays, crossed, H, below, written, linked, merge, answered⟩ := reached.crossed
    obtain ⟨_, _, state, _⟩ := udp.aligned
    have through := below.items (items.map PublicUdpHistoryItem.layerEvent)
      (udpRan_host_items_cross host _)
    rw [List.map_map] at through
    refine ⟨lower, ip, tcp, state.kept.toKept, stays, _, _, ?_, terminal written, ?_,
      .second (items.map PublicUdpHistoryItem.layerEvent) merge
        (fun b here => by rw [(udpRan_host_items_below host).1] at here; cases here)
        (udpRan_host_items_below host).2,
      answered.on_second (udpRan_host_items_lifted host _ _ _ _ _ _)⟩
    · change PublicUdpCrossing [] history.log (crossed ++ items.map PublicUdpHistoryItem.layerEvent)
      rw [logEq]
      exact through
    constructor
    · rw [linked.1, came_append, (udpRan_host_items_lifted host _ _ _ _ _ _).1, List.append_nil]
    · rw [linked.2, downs_append, (udpRan_host_items_lifted host _ _ _ _ _ _).2, List.append_nil]

private theorem public_bind_rooms {p : PublicProfile} {before after : p.UdpTable}
    (rooms : UdpRoomsMade p.udp before) {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.udp.BindError}
    (run : sockets.udp_calls.UdpSockets.bind p.udp before handle endpoint = ok (answer, after)) :
    UdpRoomsMade p.udp after := by
  obtain ⟨entries, _, _, keep⟩ := public_udp_checked_bind_keeps_bound_rows
    (udpRowsOkOfLawful p.storage.udpLayer.rows) run
  intro es i entry read member stands
  have readBefore : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok es := by
    rw [← entries]; exact read
  obtain ⟨row, beforeRow, made⟩ := rooms es i entry readBefore member stands
  exact ⟨row, keep i row beforeRow made.srcPort, made⟩

/-- A bind on the socket table moves it as returned, and records a bind the layer heard even when the layer refused
it. -/
private theorem udp_bind_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64)
    {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.udp.BindError} {next : p.UdpTable}
    (ran : sockets.udp_calls.UdpSockets.bind p.udp before.sockets.udp handle endpoint = ok (answer, next)) :
    ∃ after seen, UdpBindStep before.sockets.udp handle endpoint model after seen ∧ model.Follows seen after ∧
      PublicStepsMade p [] model seen after ∧ PublicReached p (before.withUdp next) after := by
  have stays (unheard : ∀ slot row, ¬ UdpBindEnters p.udp before.sockets.udp handle slot row) :
      ∃ after seen, UdpBindStep before.sockets.udp handle endpoint model after seen ∧ model.Follows seen after ∧
        PublicStepsMade p [] model seen after ∧ PublicReached p (before.withUdp before.sockets.udp) after :=
    ⟨model, [], .inl ⟨rfl, rfl, unheard⟩, .refl _, .none (.refl _) (.same rfl) rfl (.same rfl) rfl List.prefix_rfl rfl, reached⟩
  cases udpSockets_checked_bind_of_run ran with
  | invalidHandle _ lookup => exact stays fun _ _ enters => nomatch Library.ok_inj (lookup.symm.trans enters.1)
  | missingRow _ lookup row =>
    refine stays fun _ _ enters => ?_
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (lookup.symm.trans enters.1))
    exact nomatch Library.ok_inj (row.symm.trans enters.2.1)
  | occupiedRow _ _ lookup read occupied =>
    refine stays fun _ _ enters => ?_
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (lookup.symm.trans enters.1))
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans enters.2.1))
    exact occupied enters.2.2.port
  | checked slot row result final lookup read _ layer =>
    by_cases free : UdpLayerSim.Unbound (udpMemOf p.udp) row
    swap
    · have unchanged : final = before.sockets.udp.udp := by
        cases (bind_at_effect _ _ _ _ _ _).mp layer with
        | invalid | missing | occupied | inUse => rfl
        | noPort _ here open_ | drawn _ here open_ | named _ here open_ =>
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans here))
          exact (free open_).elim
      subst unchanged
      refine stays fun _ _ enters => ?_
      obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (lookup.symm.trans enters.1))
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans enters.2.1))
      exact free enters.2.2
    let next : p.UdpTable := { before.sockets.udp with udp := final }
    let req : BindRequest := { address := endpoint.address, port := endpoint.port, remote := none }
    let out := Slice.new U8
    let items := selectedBindItems slot req result out
    let extension : PublicUdpLog := items.map fun item => .model (PublicUdpHistoryItem.layerEvent item)
    have rows := udpRowsOkOfLawful p.storage.udpLayer.rows
    have table := public_bind_occupied reached.udp.carrier.table minted lookup (bind_at_frame rows layer)
    have rooms := public_bind_rooms reached.udp.rooms ran
    have refused : ∀ why, result = .Refused why → final.rows = before.sockets.udp.udp.rows := by
      intro why eq
      subst result
      have unchanged : next = before.sockets.udp ∨
          ∃ error : sockets.udp.BindError, error = .Unaddressable ∧ endpoint.port = 0#u16 ∧
            next = { before.sockets.udp with udp := drewPort before.sockets.udp.udp } := by
        cases why <;> exact
          (udpSockets_checked_bind_refused_state p.storage.udpLayer.rows ran).elim Or.inl
            (fun changed => .inr ⟨_, changed⟩)
      rcases unchanged with stutter | ⟨_, _, _, drawn⟩
      · exact congrArg (fun table : p.UdpTable => table.udp.rows) stutter
      · exact congrArg (fun table : p.UdpTable => table.udp.rows) drawn
    obtain ⟨q, tagged, st, aligned⟩ := reached.udp.aligned
    obtain ⟨place, reply, q', advanced⟩ :=
      public_bind_source_state p.storage.udpLayer.rows (Lawful.of_chain p.storage.udpLayer.metas)
        (Lawful.of_chain p.storage.udpLayer.payload) model.base.udpLayer
        st read free out layer refused
    let cfg := cfgWithLive model.base.udpCfg q.live
    let run := [RetainedUdpEvent.configured (.pull (.base (.ordinary (bindTold cfg q.res.udp req place reply))))]
    let history : PublicSourceHistory := { model.udp with
      ordinary := model.udp.ordinary ++ run
      log := model.udp.log ++ extension
      entries := bindSourceEntries cfg slot result model.udp.entries }
    have modelLog : history.log.model = model.udp.log.model ++ items.map PublicUdpHistoryItem.layerEvent := by
      change PublicUdpLog.model (model.udp.log ++ extension) = _
      rw [PublicUdpLog.model_append]
      congr 1
    have lookupLog : history.log.lookups = model.udp.log.lookups := by
      change PublicUdpLog.lookups (model.udp.log ++ extension) = _
      rw [PublicUdpLog.lookups_append]
      simp [extension, PublicUdpLog.lookups]
    have sends : history.log.sends = model.udp.log.sends := by
      change PublicUdpLog.sends (model.udp.log ++ extension) = _
      rw [PublicUdpLog.sends_append]
      simp [extension, PublicUdpLog.sends]
    have logged := reached.udp.carrier.rows.1
    have slotReport : final.send_error = before.sockets.udp.udp.send_error ∧
        final.send_error_at = before.sockets.udp.udp.send_error_at := by
      rw [(bind_at_frame rows layer).fields]; exact ⟨rfl, rfl⟩
    have sizes : udpSizes final = udpSizes before.sockets.udp.udp := by rw [(bind_at_frame rows layer).fields]
    obtain ⟨owing, ledger, owed⟩ := reached.udp.ledger
    have host := selectedBindItems_host slot req result out
    have quiet := selectedBindItems_quiet slot req result out
    have quietItems : ∀ item ∈ items.map PublicUdpHistoryItem.layerEvent, item.finish = none := by
      intro item member
      obtain ⟨entry, old, rfl⟩ := List.mem_map.mp member
      exact quiet entry old
    rw [← modelLog] at advanced
    cases result with
    | Refused why =>
      have aligned' : PublicUdpOrdinalAlignment model.accepted history tagged :=
        ⟨aligned.sources, aligned.ordinary, aligned.owed, aligned.sends.trans sends.symm⟩
      have rows' : history.OnRows p.udp model.base.udpCfg model.base.udpFacts model.udpRows
          { before.sockets with udp := next } :=
        ⟨by rw [lookupLog]; exact logged, q', tagged, advanced⟩
      have there := public_bind_valid reached host (history := history)
        (accepted := model.accepted) rfl rfl (.refl _)
        ⟨rows'.carrier table aligned'.source_positions, ⟨q', tagged, advanced, aligned'⟩,
          ⟨owing, ledger, owed.kept slotReport⟩, rooms, reached.udp.order⟩
        (fun ended => ended.quiet quietItems) sizes
      exact ⟨_, _, .inr ⟨slot, row, _, final, ⟨lookup, read, free⟩, layer, cfg, q.res.udp, place, reply, rfl, rfl⟩, there⟩
    | Bound port =>
      let recheck : PublicSourceEntry → PublicSourceEntry := .onRow slot (·.rechecked cfg.s4 cfg.s6 cfg.addrs)
      let accepted := model.accepted.map (PublicUdpOrdinalEntry.mapSource recheck)
      have frame {past} (terminal : UdpEndsRead model.accepted model.ended past) :=
        publicUdp_bind_source_ordinal_frame cfg slot aligned logged ledger owed terminal
          (next := history) rfl rfl sends lookupLog slotReport quietItems
      obtain ⟨_, _, _, _, _, past, _, _, terminal, _, _⟩ := reached.crossed
      obtain ⟨ordinal, positions, logged', ledger', owed', _, _⟩ := frame terminal
      have rows' : history.OnRows p.udp model.base.udpCfg model.base.udpFacts model.udpRows
          { before.sockets with udp := next } :=
        ⟨logged', q', tagged, advanced⟩
      have there := public_bind_valid reached host (history := history) (accepted := accepted)
        rfl rfl (.mapSource _ ((KeepsBootstraps.rechecked _ _ _).onRow slot))
        ⟨rows'.carrier table positions, ⟨q', tagged, advanced, ordinal⟩, ⟨owing, ledger', owed'⟩, rooms,
          UdpLedgerKept.order (.mapSource _ ((KeepsBootstraps.rechecked _ _ _).onRow slot)) reached.udp.order⟩
        (fun terminal => (frame terminal).2.2.2.2.2.1) sizes
      exact ⟨_, _, .inr ⟨slot, row, _, final, ⟨lookup, read, free⟩, layer, cfg, q.res.udp, place, reply, rfl, rfl⟩, there⟩

/-- A public bind is a copy of the interface's settings to UDP, then a bind on its table. -/
theorem PublicCall.bindUdp_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {endpoint : sockets.ListenEndpoint}
    {answer : core.result.Result Unit sockets.udp.BindError} {next : p.Sockets}
    (ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets handle endpoint = ok
      (answer, next)) :
    (PublicCall.bindUdp (p := p) (before := before) handle minted endpoint answer next ran).StepsSaw model := by
  obtain ⟨read, copied, table, ⟨reread, copy⟩, bind, rfl⟩ := public_bind_of_run ran
  obtain ⟨rows, mid, first, steps, saw, ⟨_, _, shown, alone, silent⟩, rowsMade⟩ := PublicPollRan.madeNone reached
    ((PublicPollAt.copyToUdp reached reread copy).weaken (fun _ h => h) fun _ _ _ h => ⟨h.2, h.1⟩)
  obtain rfl : rows = [] := List.map_eq_nil_iff.mp steps
  obtain ⟨after, rest, step, follows, made, there⟩ := udp_bind_steps saw.there minted bind
  obtain ⟨-, run, items, rfl⟩ := step.udpRan
  obtain ⟨-, links, -, -, -, -, -, deviceFrames, noDevice, noRead, over⟩ := udpRan_seen_others (p := p) run items
  refine .made ⟨read, copied, mid, first, _, ⟨reread, copy⟩, .of_logged saw.follows alone shown silent, step, rfl⟩
    { follows := saw.follows.trans follows
      device := List.filterMap_append.trans (by
        rw [show List.filterMap _ first = [] from saw.device.1]; exact noDevice)
      ipSteps := ⟨[], rfl, rowsMade.trans made⟩
      frames := ?_
      bypass := fun op here => ?_
      read := fun frame here => ?_
      overLimit := fun frame here => ?_ } there
  · rw [PublicObservation.links_append, linkDeviceFrames_append, saw.frames, links]
    exact ((congrArg (PublicObservation.deviceLinkFrames first ++ ·) deviceFrames).symm.trans
      List.filterMap_append.symm)
  · exact reached.lower.medium.trans
      (saw.bypass op ((List.mem_append.mp here).resolve_right (by simp [udpRanSeen])))
  · rw [PublicObservation.framesRead, List.filterMap_append] at here
    refine saw.read frame ((List.mem_append.mp here).resolve_right fun late => ?_)
    rw [show List.filterMap _ _ = [] from noRead] at late; cases late
  · rw [PublicObservation.framesOverLimit, List.filterMap_append] at here
    refine saw.overLimit frame ((List.mem_append.mp here).resolve_right fun late => ?_)
    rw [show List.filterMap _ _ = [] from over] at late; cases late

#print axioms PublicCall.bindUdp_steps

end StackGlue.Poll
