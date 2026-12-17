import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressArrive
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEnd
import UdpLayer.Step.Boot

/-! # The end of a permission on the history

Native `end_ipv4_bootstrap` writes the permission of one row and no send queue. The
model's host loses the port's permission by its own call and answer. Every entry stays,
those from 0.0.0.0 with the check they had. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsCe (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The call and its answer, as the layer's history has them. -/
def udpEndItems (slot : Usize) (out : Slice U8) : List UdpPullHistoryItem :=
  [.above (.call (.inl (.EndBootstrap slot, out))), .up (.answer (.inl (some (.Bootstrap slot .Ended), out)))]

theorem PublicSourceState.end_permission {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n slot : Usize} {s next : Udp UM U P Rows Addr} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (storage : UdpStorageLaws mem) (st : PublicSourceState mem c₀ facts₀ n s l h q tagged entries lookups refusal)
    {row : Socket U P} (count : (uRowsCe mem).count next.rows = (uRowsCe mem).count s.rows)
    (read : (uRowsCe mem).row s.rows slot = ok (some row))
    (wrote : (uRowsCe mem).row next.rows slot = ok (some { row with bootstrap := .Off }))
    (other : ∀ j, j ≠ slot → (uRowsCe mem).row next.rows j = (uRowsCe mem).row s.rows j)
    (frame : next = { s with rows := next.rows }) (out : Slice U8) :
    ∃ q' : RunWithConfig, PublicSourceState mem c₀ facts₀ n next
      (l ++ [.configured (.pull (.base (.ordinary (.step (.endBootstrap (handlePort (publicUdpPortHistory h) slot))
        (.bootstrap .ended)))))])
      (h ++ (udpEndItems slot out).map PublicUdpHistoryItem.layerEvent) q' tagged entries lookups refusal := by
  have rows := udpRowsOkOfLawful storage.rows
  have body := st.body
  have error : next.send_error = s.send_error ∧ next.send_error_at = s.send_error_at := by rw [frame]; exact ⟨rfl, rfl⟩
  have sameTx : SameSendQueues mem s.rows next.rows := by
    intro i
    by_cases here : i = slot
    · subst here; exact .inr ⟨_, _, read, wrote, rfl, rfl⟩
    · obtain ⟨o, _, was⟩ := rows.law.agree s.rows i
      cases o with
      | none => exact .inl ⟨was.row, (other i here).trans was.row⟩
      | some old => exact .inr ⟨old, old, was.row, (other i here).trans was.row, rfl, rfl⟩
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (rows.past _ _ slot body.count (Nat.le_of_not_lt past)))
  obtain ⟨before, reads⟩ := body.toNonTx
  rw [← publicSourceOrdinaryState_rows refusal s] at reads
  obtain ⟨r0, agree0, sim0⟩ := before.toEmptyTxSim rows reads
  obtain ⟨x, next0, native⟩ := end_sim mem rows sim0 0#u64 slot out
  obtain ⟨host', answered, _⟩ := native.after
  -- The same call on the table without its send queues.
  rw [publicSourceOrdinaryState_rows] at agree0
  obtain ⟨row0, read0, same0⟩ := agree0.row_some_of_left rows inside read
  obtain ⟨_, back, read0', access⟩ := storage.rows.1 r0 slot
  obtain rfl := Library.ok_inj (read0.symm.trans read0')
  obtain ⟨count0, rows0⟩ := storage.rows.2.1 _ _ row0 back access { row0 with bootstrap := .Off }
  have ran := native.returns
  unfold Udp.call at ran
  simp only [Udp.end_bootstrap, access, Std.bind_ok, uncurry_apply_pair] at ran
  obtain ⟨answer, pair⟩ := Prod.mk.inj (Library.ok_inj ran)
  obtain ⟨made, _⟩ := Prod.mk.inj pair
  subst answer made
  have agree : SameNonTxRows mem n (back (some { row0 with bootstrap := .Off })) next.rows := by
    refine ⟨count0.trans agree0.count2, count.trans body.count, fun i hi => ?_, fun i s1 s2 hi h1 h2 => ?_⟩
    · by_cases here : i = slot
      · subst here
        rw [(rows0 i).trans (ite_eq_left rfl), wrote]; simp
      · rw [(rows0 i).trans (ite_eq_right here), other i here]; exact (agree0.none_iff i hi).symm
    · by_cases here : i = slot
      · subst here
        obtain rfl := Option.some.inj (Library.ok_inj (((rows0 i).trans (ite_eq_left rfl)).symm.trans h1))
        obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans h2))
        exact { same0.symm with bootstrap := rfl }
      · exact (agree0.some_eq i s2 s1 hi ((other i here).symm.trans h2)
          (((rows0 i).trans (ite_eq_right here)).symm.trans h1)).symm
  let udp' : Udp.Host.Run := { q.res.udp with host := host' }
  let p := handlePort (publicUdpPortHistory h) slot
  have noneEnds : ∀ p', Udp.Host.Event.endBootstrap (Message := Msg) p = .permitBootstrap p' →
      Udp.Host.Result.bootstrap (Message := Msg) .ended = .bootstrap .permitted → False := fun _ no => by cases no
  have step : Udp.Host.RunStep (Message := Msg) q.res.udp (.step (.endBootstrap p) (.bootstrap .ended)) udp' :=
    Udp.Host.runStep_step_iff.mpr ⟨(fun _ no => by cases no), (fun _ _ _ no => by cases no), answered.step,
      (Udp.Host.sending_after_eq_self noneEnds _).symm, rfl, rfl⟩
  have pending : q.res.pending = q.res.pending.map (Udp.Host.PendingSend.after q.res.udp.host
      (.endBootstrap p) (.bootstrap (Message := Msg) .ended)) := by
    refine (List.map_id _).symm.trans (List.map_congr_left fun x _ => ?_)
    simp [Udp.Host.PendingSend.after, Udp.Host.EndsSend]
  have resStep : Udp.Host.ResolutionEvent.step (effectiveConfigFacts facts₀ c₀ q.live) q.res
      (.ordinary (.step (.endBootstrap p) (.bootstrap .ended))) { q.res with udp := udp' } :=
    ⟨body.agrees, body.agrees, trivial, step, pending⟩
  have runs := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary
        (.step (.endBootstrap p) (.bootstrap .ended))))))
      { q with res := { q.res with udp := udp' } } from ⟨rfl, resStep⟩)
  have table : UdpNonTxBody mem (cfgWithLive c₀ q.live) (publicSourceOrdinaryState refusal next) udp'
      (publicUdpPortHistory (h ++ (udpEndItems slot out).map PublicUdpHistoryItem.layerEvent)) n := by
    rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, ← publicUdpPortHistory_eq]
    have shadow := UdpNonTxBody.of_sim answered.sim
    rw [show ups (projectUdpHistory (udpEndItems slot out)) =
      [.answer (some (.Bootstrap slot .Ended), out)] from rfl]
    refine shadow.with_state (sending := q.res.udp.sending) rows
      (by rw [publicSourceOrdinaryState_rows refusal next]; exact agree) ?_
    rw [frame]
    cases refusal <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨{ q with res := { q.res with udp := udp' } }, runs, ?_, by rw [error.1, error.2]; exact st.notUnfit,
    body.with_nonTx table sameTx rfl (by rw [frame]) error,
    fun empty => (st.slotSound (error.1.symm.trans empty)).ordinary resStep (by simp),
    fun empty => st.lookupSound (error.1.symm.trans empty), ?_⟩
  · refine publicUdp_append_base_events (events := [.ordinary (.step (.endBootstrap p) (.bootstrap .ended))])
      (step := udpEndItems slot out) st.kept ⟨_, runs⟩ rfl ?_ ?_ .nil
    · show [Sum.inl (Udp.Host.Call.endBootstrap (handlePort (publicUdpPortHistory h) slot))] = _
      rw [publicUdpPortHistory_eq, show tookAbove udpPullReading (publicUdpLayerItems h) (udpEndItems slot out) =
        [udpPullReading.above (ups (publicUdpLayerItems h)) (.call (.inl (.EndBootstrap slot, out)))] from rfl,
        udpPullReading_above_call_inl]
      rfl
    · exact .cons rfl .nil
  · intro i sock now
    by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (wrote.symm.trans now))
      exact ⟨(fun no => nomatch no), (st.checks i row read).2⟩
    · exact st.checks i sock ((other i here).symm.trans now)

end StackGlue.Poll
