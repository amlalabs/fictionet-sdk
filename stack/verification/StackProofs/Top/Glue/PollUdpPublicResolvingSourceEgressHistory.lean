import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront

/-! # The one history of a step that asked IP for a SEND

`PublicSourceHistory.extended` puts a step's run events and log items after a
history. `PublicSourceHistory.OnRows.prepared` names the head native `prepare`
took, at the state it left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem publicLayerLog_model (items : List UdpPullHistoryItem) :
    (publicLayerLog items).model = items.map PublicUdpHistoryItem.layerEvent ∧ (publicLayerLog items).lookups = [] := by
  constructor <;>
  · induction items with
    | nil => rfl
    | cons item rest ih => first | exact congrArg (_ :: ·) ih | exact ih

theorem PublicSourceLookupsLogged.more {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries lookups log)
    (later : List PublicSourceLookupEvent) : PublicSourceLookupsLogged entries lookups (log ++ later) :=
  fun i hop some_ => let ⟨e, he, slot, pos, source, logged⟩ := old i hop some_
    ⟨e, he, slot, pos, source, List.mem_append_left _ logged⟩

theorem PublicSourceLookupsLogged.settled {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries lookups log) :
    PublicSourceLookupsLogged (entries.map (·.settled)) lookups log :=
  old.map (·.settled) fun e => ⟨e.settled_occ, e.settled_pos⟩

/-- The entry `e` started to wait for `hop`. -/
theorem PublicSourceLookupsLogged.waits {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries lookups log)
    {e : PublicSourceEntry} (queued : e ∈ entries) (head : e.pos = 0) (source : addresses.Address) (hop : U128) :
    PublicSourceLookupsLogged entries (lookups.set e.slot (.resolving hop)) (log ++ [.waits e.occ source hop]) := by
  intro i hop' some_
  by_cases here : i = e.slot
  · subst here
    rw [show lookups.set e.slot (.resolving hop) e.slot = _ from Function.update_self ..] at some_
    obtain rfl := Option.some.inj some_
    exact ⟨e, queued, rfl, head, source, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
  · rw [show lookups.set e.slot (.resolving hop) i = lookups i from Function.update_of_ne here ..] at some_
    exact old.more _ i hop' some_

/-- Nothing waited on row `i`. -/
theorem ColdWildcardLookups.set_idle {lookups : ColdWildcardLookups} {i : Usize} (idle : lookups i = .none) :
    lookups.set i .none = lookups := by
  rw [← idle]; exact Function.update_eq_self ..

section History

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem PublicSourceHistory.extended {history : PublicSourceHistory} {set' : Sockets}
    {ordinary : List RetainedUdpEvent} {log : PublicUdpLog} {items : List UdpPullHistoryItem}
    {waits : List PublicSourceLookupEvent} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {lookups : ColdWildcardLookups}
    (model : log.model = items.map PublicUdpHistoryItem.layerEvent) (looks : log.lookups = waits)
    (logged : PublicSourceLookupsLogged entries lookups (history.log.lookups ++ waits))
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n set'.udp.udp (history.ordinary ++ ordinary)
      (history.log.model ++ items.map PublicUdpHistoryItem.layerEvent) q tagged entries lookups refusal) :
    (history.next ordinary log entries refusal lookups).OnRows udp c₀ facts₀ n set' := by
  refine ⟨?_, q, tagged, ?_⟩
  · change PublicSourceLookupsLogged entries lookups (PublicUdpLog.lookups (history.log ++ log))
    rw [PublicUdpLog.lookups_append, looks]; exact logged
  · change PublicSourceState _ c₀ facts₀ n _ (history.ordinary ++ ordinary)
      (PublicUdpLog.model (history.log ++ log)) q tagged entries lookups refusal
    rw [PublicUdpLog.model_append, model]; exact st

/-- The same when the run and the layer boundary saw nothing. -/
theorem PublicSourceHistory.extended_quiet {history : PublicSourceHistory} {set' : Sockets} {log : PublicUdpLog}
    {waits : List PublicSourceLookupEvent} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {lookups : ColdWildcardLookups} (model : log.model = []) (looks : log.lookups = waits)
    (logged : PublicSourceLookupsLogged entries lookups (history.log.lookups ++ waits))
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n set'.udp.udp history.ordinary history.log.model q tagged
      entries lookups refusal) :
    (history.next [] log entries refusal lookups).OnRows udp c₀ facts₀ n set' :=
  PublicSourceHistory.extended (items := []) model looks logged (by simpa only [List.map_nil, List.append_nil] using st)

/-- The head native `prepare` took, and the state it left. -/
theorem PublicSourceHistory.OnRows.prepared (storage : UdpStorageLaws (udpMemOf udp))
    {history : PublicSourceHistory} {set : Sockets} {ready : UdpState} {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (initial : history.OnRows udp c₀ facts₀ n set)
    (run : udpPrepare (udpMemOf udp) set.udp.udp now = ok (some unit, ready)) :
    PublicSourceLookupsLogged history.entries history.lookups history.log.lookups ∧
    RetainedReady (udpMemOf udp) ready n unit ∧ ready.chosen.val < n.val ∧ ready.send_error = none ∧
    ∃ q tagged, PublicSourceState (udpMemOf udp) c₀ facts₀ n ready history.ordinary history.log.model q tagged
        (history.entries.map (·.settled)) history.lookups none ∧
      ((∃ e, PublicSourceEntryPrepared (udpMemOf udp) c₀ n history set.udp.udp ready now unit e ∧
          e.Asked (cfgWithLive c₀ q.live) ready unit ∧ e.sendSource ready = e.sendSource set.udp.udp) ∨
        ∃ earlier packet later src addrs sent,
          ColdWildcardOrdinarySelected (udpMemOf udp) c₀ ready q tagged earlier later packet src addrs sent unit ∧
          packet.request.destination = toAddress unit.requested.destination ∧
          PublicSourceOrdinaryPrepared (udpMemOf udp) c₀ facts₀ n history set.udp.udp ready now unit q packet src
            addrs sent) := by
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨clear, ⟨s1, native⟩, inside, free, same4, same6, next⟩ :=
    st.prepare_front (udpRowsOkOfLawful storage.rows) run
  refine ⟨logged, native.ready, inside, free, q, tagged, next, ?_⟩
  cases front : publicSourceAt history.entries ready.chosen 0 with
  | true =>
    obtain ⟨e, queued, slot, head⟩ := publicSourceAt_iff.mp front
    have asked := next.body.entry_asked queued head native.ready slot.symm
    have source : e.sendSource ready = e.sendSource set.udp.udp := by
      unfold PublicSourceEntry.sendSource
      cases e.occ with
      | named _ | bootstrap _ => rfl
      | wildcard t =>
        change coldWildcardResolvedAddr _ ready.source4 ready.source6 = _
        rw [same4, same6]
    exact .inl ⟨e, ⟨queued, head, slot.symm, ⟨s1, native⟩,
      ⟨q.live, st.body.config, { asked with source := asked.source.trans source, held := fun own => source ▸ asked.held own }⟩,
      clear⟩, asked, source⟩
  | false =>
    obtain ⟨earlier, packet, later, src, addrs, sent, selected, df, destination⟩ := next.ordinary_selected native.ready
      (by rw [publicSourceAt_map fun e => ⟨e.settled_slot, e.settled_pos⟩]; exact front)
    exact .inr ⟨earlier, packet, later, src, addrs, sent, selected, destination,
      ⟨front, ⟨s1, native⟩, st.run, ⟨_, _, _, selected⟩, df, st.body.ordinary_idle front, clear⟩⟩

end History

end StackGlue.Poll
