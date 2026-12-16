import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingState
import StackProofs.Top.Glue.PollUdpColdWildcardManyArrive
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenance

/-! # Native UDP `arrive` and `unblocked` on a table whose wildcards wait for a lookup

`ColdWildcardManyResolvingBody.with_nonTx` is the frame for a step that touches
no send queue. A UDP arrival reads no send queue and no wait, so every lookup and
every tracked wildcard stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ResolvingArrive

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsRa (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem ColdWildcardManyResolvingBody.toNonTx {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal) :
    UdpNonTxBody mem c (coldWildcardOrdinaryState refusal s) q.udp ups n ∧ UdpTxReads mem c n s.rows := by
  constructor
  · cases refusal with
    | none =>
      exact { b with
        errs := b.report
        emptyRow := fun i hi hN => (b.emptyRow i hi hN).2
        row := fun i sock hi hR => ⟨(b.fifo i sock hi hR).handle, (b.fifo i sock hi hR).rx⟩ }
    | some r =>
      exact { b with
        config := { b.config with send_error := .inl rfl }
        errs := b.report.2.2.1
        emptyRow := fun i hi hN => (b.emptyRow i hi hN).2
        row := fun i sock hi hR => ⟨(b.fifo i sock hi hR).handle, (b.fifo i sock hi hR).rx⟩ }
  · intro i sock hi hR
    obtain ⟨es, met, pay, tx⟩ := (b.fifo i sock hi hR).tx
    exact ⟨es, met, pay, tx.view, tx.cap⟩

/-- The frame with the new report given. The table facts may come from a state
with another pending send error. -/
private theorem ColdWildcardManyResolvingBody.with_nonTx_report {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s s' : UdpState} {q : Udp.Host.RunWithResolution} {udp' : Udp.Host.Run} {ups ups' : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {error : Option fictionet_interface_datagrams.SendRefusal}
    (b : ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal)
    (t : UdpNonTxBody mem c { s' with send_error := error } udp' ups' n)
    (sameTx : SameSendQueues mem s.rows s'.rows) (sameSending : udp'.sending = q.udp.sending)
    (sameChosen : s'.chosen = s.chosen)
    (sameError : s'.send_error = s.send_error ∧ s'.send_error_at = s.send_error_at)
    (report : ColdWildcardManyReport mem s' udp'.errors n refusal) :
    ColdWildcardManyResolvingBody mem c s' { q with udp := udp' } ups' n tagged tracked lookups refusal :=
  have live : ∀ {i}, (∃ sock, (uRowsRa mem).row s.rows i = ok (some sock)) →
      ∃ sock, (uRowsRa mem).row s'.rows i = ok (some sock) := fun ⟨_, read⟩ =>
    let ⟨sk, read', _⟩ := sameSendQueues_row_after sameTx read
    ⟨sk, read'⟩
  { b with
    config := { t.config with send_error := by rw [sameError.1, sameError.2]; exact b.config.send_error }
    bootstrapMode := t.bootstrapMode, ephemeral := t.ephemeral
    count := t.count, slots := t.slots, ports := t.ports, nodup := t.nodup, apart := t.apart
    heldPorts := t.heldPorts, report := report, sentBound := t.sentBound
    perm := by rw [sameSending]; exact b.perm
    far := t.far, boot := t.boot
    agrees := b.agrees.trans sameSending.symm
    queuedPhase := fun w hw => by rw [sameChosen, sameError.1]; exact b.queuedPhase w hw
    present := fun w hw => ⟨(b.present w hw).1, live (b.present w hw).2⟩
    heads := fun i sk hi read some => by
      obtain ⟨old, readOld, tx, wait⟩ := sameSendQueues_row_before sameTx read
      rw [← wait]; exact b.heads i old hi readOld (by rw [tx]; exact some)
    emptyRow := fun i hi read => ⟨(b.emptyRow i hi (sameSendQueues_none_before sameTx read)).1, t.emptyRow i hi read⟩
    fifo := fun i sk hi read => by
      obtain ⟨old, readOld, sameQueue, _⟩ := sameSendQueues_row_before sameTx read
      obtain ⟨es, met, pay, tx⟩ := (b.fifo i old hi readOld).tx
      exact ⟨(t.row i sk hi read).handle, (t.row i sk hi read).rx, es, met, pay, sameQueue ▸ tx.view,
        tx.cap, tx.wildcards, tx.ordinary.imp fun _ _ kept => kept.with_ports_boots⟩
    tagPresent := fun e he => ⟨(b.tagPresent e he).1, live (b.tagPresent e he).2⟩
    emptyReady := fun i sk hi read none' => by
      obtain ⟨old, readOld, tx, wait⟩ := sameSendQueues_row_before sameTx read
      rw [← wait]; exact b.emptyReady i old hi readOld (by rw [tx]; exact none') }

/-- Frame for a step that touches no send queue, no wait and no pending send error. -/
theorem ColdWildcardManyResolvingBody.with_nonTx {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s s' : UdpState} {q : Udp.Host.RunWithResolution} {udp' : Udp.Host.Run} {ups ups' : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal)
    (t : UdpNonTxBody mem c (coldWildcardOrdinaryState refusal s') udp' ups' n)
    (sameTx : SameSendQueues mem s.rows s'.rows) (sameSending : udp'.sending = q.udp.sending)
    (sameChosen : s'.chosen = s.chosen)
    (sameError : s'.send_error = s.send_error ∧ s'.send_error_at = s.send_error_at) :
    ColdWildcardManyResolvingBody mem c s' { q with udp := udp' } ups' n tagged tracked lookups refusal := by
  cases refusal with
  | none => exact b.with_nonTx_report (error := s'.send_error) t sameTx sameSending sameChosen sameError t.errs
  | some r =>
    obtain ⟨err, errAt, _, lt, old, read⟩ := b.report
    refine b.with_nonTx_report (error := none) t sameTx sameSending sameChosen sameError
      ⟨sameError.1.trans err, sameError.2.trans errAt, t.errs, lt, ?_⟩
    obtain ⟨sk, read', _⟩ := sameSendQueues_row_after sameTx read
    exact ⟨sk, read'⟩

/-- The same arrival on the state the ordinary run sees. -/
private theorem arrive_ordinaryState {mem : memory.Memory UM U P Rows Addr} {s next : UdpState}
    {now : U64} {b : Bl} {a : UdpEffect.TakeArrival}
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (run : (UdpTakes mem).arrive s now b = ok (a, next)) :
    (UdpTakes mem).arrive (coldWildcardOrdinaryState refusal s) now b =
      ok (a, coldWildcardOrdinaryState refusal next) := by
  cases refusal with
  | none => exact run
  | some _ => exact udp_arrive_with_send_error none run

/-- Every native return of `Udp.arrive`. Only the ordinary run `q` moves, by the
one event `ev`. -/
theorem ColdWildcardManyResolvingState.arrive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {now : U64} {b : Bl} {a : UdpEffect.TakeArrival}
    (storage : UdpStorageLaws mem) (layerFacts : LayerFactsOf c₀ facts₀)
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n s l h q tagged tracked lookups refusal)
    (evidence : Udp.Host.udpArrivalEvidence b)
    (run : (UdpTakes mem).arrive s now b = ok (a, next)) :
    ∃ (ev : Udp.Host.Ev Msg) (q' : RunWithConfig),
      ev.below = [belowOf (.record b)] ∧ ev.above = [] ∧ a ≠ .Held ∧ Hands Udp.Host.udpBack b a ∧
      UdpArriveRxOnly mem s next ∧
      ColdWildcardManyResolvingState mem c₀ facts₀ n next
        (l ++ [.configured (.pull (.base (.ordinary ev)))]) (h ++ .below b :: answer a)
        q' tagged tracked lookups refusal := by
  have rows := udpRowsOkOfLawful storage.rows
  have body := st.body
  have rxOnly := udp_arrive_rxOnly_of_run rows run
  have sameTx := rxOnly.sameSendQueues rows
  have live := layerFactsOf_effective layerFacts q.live
  obtain ⟨before, reads⟩ := body.toNonTx
  rw [← coldWildcardOrdinaryState_rows refusal s] at reads
  obtain ⟨r0, agree0, sim0⟩ := before.toEmptyTxSim rows reads
  obtain ⟨a', next0, native⟩ :=
    arrive_sim mem (UdpLayerRfc.Lawful.of_chain storage.metas) (UdpLayerRfc.Lawful.of_chain storage.payload) rows
      body.config.cfg_ok sim0 now b _ live.settings live.host_addresses live.send_tunnel_ports evidence
  obtain ⟨ev, udp0, result⟩ := native.event
  obtain ⟨next', run', agree', _, sameCfg⟩ := arrive_sameNonTx rows agree0 native.arrive
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (run'.symm.trans (arrive_ordinaryState refusal run)))
  obtain ⟨factual, step⟩ := arrive_ev_lift_sending result.above result.factual result.step
  let udp' : Udp.Host.Run := { udp0 with sending := q.res.udp.sending }
  have resStep : Udp.Host.ResolutionEvent.step (effectiveConfigFacts facts₀ c₀ q.live) q.res
      (.ordinary ev) { q.res with udp := udp' } :=
    ⟨body.agrees, body.agrees, factual, step, result.pending _⟩
  have runs := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary ev))))
      { q with res := { q.res with udp := udp' } } from ⟨rfl, resStep⟩)
  have table : UdpNonTxBody mem (cfgWithLive c₀ q.live) (coldWildcardOrdinaryState refusal next) udp'
      (ups (projectUdpHistory (h ++ .below b :: answer a'))) n := by
    rw [projectUdpHistory_append, ups_append]
    have shadow := UdpNonTxBody.of_sim result.sim
    cases a' <;> exact shadow.with_state rows agree'.symm sameCfg
  have error := rxOnly.sendError
  exact ⟨ev, { q with res := { q.res with udp := udp' } }, result.below, result.above, native.not_held,
    native.hands, rxOnly, runs,
    kept_append_retained_arrival st.kept ⟨_, runs⟩ result.below result.above result.up result.down,
    by rw [error.1, error.2]; exact st.notUnfit,
    body.with_nonTx table sameTx rfl (by rw [rxOnly.fields]) error,
    fun empty => (st.slotSound (error.1.symm.trans empty)).ordinary resStep result.noDelivery,
    fun empty => st.lookupSound (error.1.symm.trans empty)⟩

/-- Native `unblocked` clears deferral marks and nothing else. -/
theorem ColdWildcardManyResolvingState.unblocked {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (storage : UdpStorageLaws mem)
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n s l h q tagged tracked lookups refusal)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok next) :
    UdpUnblocked mem s next ∧ SameSendQueues mem s.rows next.rows ∧
    (next.send_error = s.send_error ∧ next.send_error_at = s.send_error_at) ∧
    ColdWildcardManyResolvingState mem c₀ facts₀ n next l h q tagged tracked lookups refusal := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨read, all⟩ := udp_unblocked_of_run rows st.body.count run
  have sameTx := all.sameSendQueues rows fun sock => ⟨rfl, rfl⟩
  rw [← coldWildcardOrdinaryState_rows refusal s] at all
  have table := st.body.toNonTx.1.with_sockets next.deferred_at all fun sock => ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  have sameFields : coldWildcardOrdinaryState refusal next =
      { coldWildcardOrdinaryState refusal s with rows := next.rows, deferred_at := next.deferred_at } := by
    conv_lhs => rw [read.fields]
    conv_rhs => rw [read.fields]
    cases refusal <;> rfl
  rw [← sameFields] at table
  have error : next.send_error = s.send_error ∧ next.send_error_at = s.send_error_at := by
    rw [read.fields]; exact ⟨rfl, rfl⟩
  exact ⟨read, sameTx, error, st.run, st.kept, by rw [error.1, error.2]; exact st.notUnfit,
    st.body.with_nonTx table sameTx rfl (by rw [read.fields]) error,
    fun empty => st.slotSound (error.1.symm.trans empty), fun empty => st.lookupSound (error.1.symm.trans empty)⟩

end ResolvingArrive

#print axioms ColdWildcardManyResolvingBody.with_nonTx
#print axioms ColdWildcardManyResolvingState.arrive
#print axioms ColdWildcardManyResolvingState.unblocked

end StackGlue.Poll
