import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressFrame
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressKept
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLift
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationReceiveBody
import UdpLayer.Step.Close
import UdpLayer.Top.Form.Sizes

/-! # The layer's `Close` on the public source history

A close takes the port, the received datagrams and the permission of one row. The
history gains the model's close. Every accepted datagram stays where it is
queued, with its check and its lookup, and so does an owed report. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The port a row holds in the model. An unbound row holds none. -/
def udpRowPort {U P : Type} (row : Socket U P) : Udp.Host.ReceivePort :=
  if row.port = 0#u16 then nullPort else portOfSock row

/-- The model's close of the port of `row`. -/
def udpClosedRun {U P : Type} (row : Socket U P) : List RetainedUdpEvent :=
  [.configured (.pull (.base (.ordinary (.step (.close (udpRowPort row)) .closed))))]

/-- The close of row `slot` and its answer at the UDP boundary. -/
def udpClosedCalls (slot : Usize) (out : Slice U8) : List UdpPullHistoryItem :=
  [.above (.call (.inl (.Close slot, out))), .up (.answer (.inl (some (.Closed slot), out)))]

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev rowsCl (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Row `slot` closed, with datagrams queued or not, at any stage: lookups active or
not, a report owed or not. The queued packets `tagged`, the entries, the lookups and the
owed report are the ones before. -/
theorem PublicSourceState.close {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsCl mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s s' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {slot : Usize} {row : Socket U P}
    (st : PublicSourceState mem c₀ facts₀ n s l h q tagged entries refusal)
    (w : UdpRowWritten mem s s' slot row (UdpQueue.closed row)) (out : Slice U8) :
    ∃ q', PublicSourceState mem c₀ facts₀ n s' (l ++ udpClosedRun row)
      (h ++ (udpClosedCalls slot out).map PublicUdpHistoryItem.layerEvent) q' tagged entries refusal := by
  have body := st.body
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (w.read.symm.trans (rows.past _ _ slot body.count (Nat.le_of_not_lt past)))
  obtain ⟨before, reads⟩ := body.toNonTx
  have sameRows := publicSourceOrdinaryState_rows refusal s
  have sameRows' := publicSourceOrdinaryState_rows refusal s'
  rw [← sameRows] at reads
  obtain ⟨r0, agree0, sim0⟩ := before.toEmptyTxSim rows reads
  have read : (rowsCl mem).row (publicSourceOrdinaryState refusal s).rows slot = ok (some row) := by
    rw [sameRows]; exact w.read
  obtain ⟨shadow, readShadow, agree⟩ := agree0.row_some_of_left rows inside read
  have named : handlePort (publicUdpPortHistory h) slot = udpRowPort row :=
    (before.row slot row inside read).handle
  obtain ⟨x, next0, native⟩ := close_sim mem rows sim0 0#u64 slot out
  obtain ⟨host, effect⟩ := native.after
  obtain ⟨_, back0, access⟩ := rows.law.agree r0 slot
  obtain rfl := Library.ok_inj (access.row.symm.trans readShadow)
  have called : Udp.call mem { publicSourceOrdinaryState refusal s with rows := r0 } 0#u64 (.Close slot) out =
      ok (some (.Closed slot), { publicSourceOrdinaryState refusal s with
        rows := back0 (some (UdpQueue.closed shadow)) }, out) := by
    simp only [Udp.call, access.row_mut, Std.bind_ok, uncurry_apply_pair, UdpQueue.close_eq]
  obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj (native.returns.symm.trans called))
  let event : Udp.Host.Ev Msg := .step (.close (udpRowPort row)) .closed
  let udp' : Udp.Host.Run := { q.res.udp with host := host, sockets := q.res.udp.sockets.close (handlePort (publicUdpPortHistory h) slot) }
  have hostStep := effect.step
  rw [named] at hostStep
  have ordinary : Udp.Host.RunStep (Message := Msg) q.res.udp event udp' :=
    Udp.Host.runStep_step_iff.mpr
      { send_error_room := fun _ eq => by cases eq
        unreachable := fun _ _ _ eq => by cases eq
        step := hostStep
        sending := (Udp.Host.sending_after_eq_self (fun _ eq _ => by cases eq) _).symm
        not_bound := nofun
        errors := rfl
        sockets := congrArg q.res.udp.sockets.close named
        ephemeral_binds := rfl }
  have resStep : Udp.Host.ResolutionEvent.step (Message := Msg) (effectiveConfigFacts facts₀ c₀ q.live) q.res
      (.ordinary event) { q.res with udp := udp' } :=
    ⟨body.agrees, body.agrees, trivial, ordinary,
      (Udp.Host.pending_after_eq_self (fun _ eq _ => by cases eq) _).symm⟩
  have runs' := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary event))))
      { q with res := { q.res with udp := udp' } } from ⟨rfl, resStep⟩)
  have portsEq := publicUdpPortHistory_eq h
  have kept' := publicUdp_append_base_events (events := [.ordinary event]) (step := udpClosedCalls slot out)
    st.kept ⟨_, runs'⟩ rfl
    (by
      change [Sum.inl (Udp.Host.Call.close (udpRowPort row))] =
        [udpPullReading.above (ups (publicUdpLayerItems h)) (.call (.inl (.Close slot, out)))]
      rw [udpPullReading_above_call_inl, ← named, portsEq]; rfl)
    (by
      change List.Forall₂ udpPullReading.up [.answer (.inl (some (.Closed slot), out))]
        [Sum.inl (.result .closed)]
      exact .cons ((udpReading_up_iff (.answer (some (.Closed slot), out)) (.result .closed)).2 effect.answer) .nil)
    .nil
  have write0 := rows.law.write r0 slot shadow back0 access.row_mut (UdpQueue.closed shadow)
  have agree' : SameNonTxRows mem n (back0 (some (UdpQueue.closed shadow)))
      (publicSourceOrdinaryState refusal s').rows := by
    rw [sameRows']
    rw [sameRows] at agree0
    refine ⟨write0.count.trans agree0.count2, w.count.trans body.count, fun i hi => ?_, fun i a b hi ha hb => ?_⟩
    · rw [write0.rows i]
      by_cases here : i = slot
      · subst here; rw [w.written]; simp
      · rw [ite_eq_right here, w.other i here]; exact (agree0.none_iff i hi).symm
    · rw [write0.rows i] at ha
      by_cases here : i = slot
      · subst here
        rw [ite_eq_left rfl] at ha
        obtain rfl := Option.some.inj (Library.ok_inj ha)
        obtain rfl := Option.some.inj (Library.ok_inj (w.written.symm.trans hb))
        exact ⟨rfl, rfl, rfl, by simp [agree.rx], rfl, rfl, rfl⟩
      · rw [ite_eq_right here] at ha
        rw [w.other i here] at hb
        exact (agree0.some_eq i b a hi hb ha).symm
  have fields := w.fields
  have table : UdpNonTxBody mem (cfgWithLive c₀ q.live) (publicSourceOrdinaryState refusal s') udp'
      (publicUdpPortHistory (h ++ (udpClosedCalls slot out).map PublicUdpHistoryItem.layerEvent)) n := by
    rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, ← publicUdpPortHistory_eq]
    refine (UdpNonTxBody.of_sim effect.sim).with_state (sending := q.res.udp.sending) rows agree' ?_
    rw [fields]
    cases refusal <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have error : s'.send_error = s.send_error ∧ s'.send_error_at = s.send_error_at := by
    rw [fields]; exact ⟨rfl, rfl⟩
  refine ⟨_, runs', kept', body.with_nonTx table (w.sameTx rows rfl) rfl (octets_of_base (after := { q.res with udp := udp' }) resStep) error,
    fun empty => (st.slotSound (error.1.symm.trans empty)).ordinary resStep fun _ eq => by simp [event] at eq,
    fun empty => st.lookupSound (error.1.symm.trans empty), fun i sock now => ?_⟩
  by_cases here : i = slot
  · subst here
    obtain rfl := Option.some.inj (Library.ok_inj (w.written.symm.trans now))
    exact ⟨(nomatch ·), .inl rfl, .inl rfl⟩
  · exact st.checks i sock ((w.other i here).symm.trans now)

#print axioms PublicSourceState.close

end StackGlue.Poll
