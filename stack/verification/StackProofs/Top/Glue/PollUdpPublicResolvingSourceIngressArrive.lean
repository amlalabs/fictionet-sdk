import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressFrame
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressState
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressKept
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressBody

/-! # Native UDP `arrive` on the public table

It reads no send queue, no check of a queued entry and no wait. So every entry
stays with its phase, named or not, and the rows' own source checks stay true. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev rowsAr (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The same arrival on the state the ordinary run sees. -/
private theorem arrive_ordinary {mem : memory.Memory UM U P Rows Addr} {s next : UdpState}
    {now : U64} {b : Bl} {a : UdpEffect.TakeArrival}
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal))
    (run : (UdpTakes mem).arrive s now b = ok (a, next)) :
    (UdpTakes mem).arrive (publicSourceOrdinaryState refusal s) now b =
      ok (a, publicSourceOrdinaryState refusal next) := by
  cases refusal with
  | none => exact run
  | some _ => exact udp_arrive_with_send_error none run

/-- An arrival writes no row's own source checks. -/
private theorem arrive_checks {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s next : UdpState}
    (rxOnly : UdpArriveRxOnly mem s next) (checks : UdpTableChecksTrue mem c s) : UdpTableChecksTrue mem c next := by
  intro i sock read
  rcases rxOnly.rows with same_ | ⟨slot, old, rx', before, after⟩
  · exact checks i sock ((same_ i).symm.trans read)
  · rw [after i] at read
    by_cases here : i = slot
    · subst here
      rw [ite_eq_left rfl] at read
      obtain rfl := Option.some.inj (Library.ok_inj read)
      exact checks i old before
    · rw [ite_eq_right here] at read; exact checks i sock read

/-- Every native return of `Udp.arrive`. Only the ordinary run moves, by the one
event `ev`. -/
theorem PublicSourceState.arrive {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {s next : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {now : U64} {b : Bl} {a : UdpEffect.TakeArrival} (storage : UdpStorageLaws mem)
    (layerFacts : LayerFactsOf c₀ facts₀)
    (st : PublicSourceState mem c₀ facts₀ n s l h q tagged entries lookups refusal)
    (evidence : Udp.Host.udpArrivalEvidence b) (run : (UdpTakes mem).arrive s now b = ok (a, next)) :
    ∃ (ev : Udp.Host.Ev Msg) (q' : RunWithConfig) (gain : Option UdpRxGain),
      ev.below = [belowOf (.record b)] ∧ ev.above = [] ∧ a ≠ .Held ∧ Hands Udp.Host.udpBack b a ∧
      UdpArrivalFate mem s b a next gain ∧
      PublicSourceState mem c₀ facts₀ n next (l ++ [.configured (.pull (.base (.ordinary ev)))])
        (h ++ (.below b :: answer a).map PublicUdpHistoryItem.layerEvent) q' tagged entries lookups refusal := by
  have rows := udpRowsOkOfLawful storage.rows
  have body := st.body
  have rxOnly := udp_arrive_rxOnly_of_run rows run
  have sameTx := rxOnly.sameSendQueues rows
  have live := layerFactsOf_effective layerFacts q.live
  obtain ⟨before, reads⟩ := body.toNonTx
  obtain ⟨gain, fate⟩ := udp_arrival_fate_of_run storage (fun slot sock read => by
    have inside : slot.val < n.val := by
      by_contra past
      cases Library.ok_inj (read.symm.trans (rows.past _ _ slot body.count (Nat.le_of_not_lt past)))
    obtain ⟨es, met, pay, rx⟩ := (body.fifo slot sock inside read).rx
    exact ⟨es, met, pay, rx.view⟩) run
  rw [← publicSourceOrdinaryState_rows refusal s] at reads
  obtain ⟨r0, agree0, sim0⟩ := before.toEmptyTxSim rows reads
  obtain ⟨a', next0, native⟩ :=
    arrive_sim mem (UdpLayerRfc.Lawful.of_chain storage.metas) (UdpLayerRfc.Lawful.of_chain storage.payload) rows
      body.config.cfg_ok sim0 now b _ live.settings live.host_addresses live.send_tunnel_ports evidence
  obtain ⟨ev, udp0, result⟩ := native.event
  obtain ⟨next', run', agree', _, sameCfg⟩ := arrive_sameNonTx rows agree0 native.arrive
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (run'.symm.trans (arrive_ordinary refusal run)))
  obtain ⟨factual, step⟩ := arrive_ev_lift_sending result.above result.factual result.step
  let udp' : Udp.Host.Run := { udp0 with sending := q.res.udp.sending }
  have resStep : Udp.Host.ResolutionEvent.step (effectiveConfigFacts facts₀ c₀ q.live) q.res
      (.ordinary ev) { q.res with udp := udp' } :=
    ⟨body.agrees, body.agrees, factual, step, result.pending _⟩
  have runs := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary ev))))
      { q with res := { q.res with udp := udp' } } from ⟨rfl, resStep⟩)
  have table : UdpNonTxBody mem (cfgWithLive c₀ q.live) (publicSourceOrdinaryState refusal next) udp'
      (publicUdpPortHistory (h ++ (.below b :: answer a').map PublicUdpHistoryItem.layerEvent)) n := by
    rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, ← publicUdpPortHistory_eq]
    have shadow := UdpNonTxBody.of_sim result.sim
    cases a' <;> exact shadow.with_state rows agree'.symm sameCfg
  have error := rxOnly.sendError
  exact ⟨ev, { q with res := { q.res with udp := udp' } }, gain, result.below, result.above, native.not_held,
    native.hands, fate, runs,
    publicUdp_append_arrival st.kept ⟨_, runs⟩ result.below result.above result.up result.down,
    by rw [error.1, error.2]; exact st.notUnfit,
    body.with_nonTx table sameTx rfl (by rw [rxOnly.fields]) error,
    fun empty => (st.slotSound (error.1.symm.trans empty)).ordinary resStep result.noDelivery,
    fun empty => st.lookupSound (error.1.symm.trans empty), arrive_checks rxOnly st.checks⟩

/-- Every entry is still in its place where the send queues stayed. -/
theorem PublicSourceBody.still_queued {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState} {r' : Rows}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (sameTx : SameSendQueues mem s.rows r') :
    ∀ e ∈ entries, e.StillQueued mem s.rows r' := by
  intro e he
  obtain ⟨lt, old, read⟩ := b.present e he
  obtain ⟨new, read', sameQueue, sameWait⟩ := sameSendQueues_row_after sameTx read
  obtain ⟨es, met, pay, tx⟩ := (b.fifo _ old lt read).tx
  obtain ⟨m, at_, entry⟩ := tx.tracked e he rfl
  exact ⟨old, new, es, met, m, pay, read, read', sameQueue, sameWait, sameQueue ▸ tx.view, at_, entry⟩

#print axioms PublicSourceState.arrive
#print axioms PublicSourceBody.still_queued

end StackGlue.Poll
