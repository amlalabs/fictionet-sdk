import StackProofs.Top.Glue.PollPublicPollJoinUdpLeave

/-! # UDP goes on and passes nothing

No datagram ends and none leaves its row, so each keeps its number and its place. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p}

/-- Native code passed nothing up or down and took nothing off a row. The run may have new
settings and the checks of some entries may be new. -/
theorem PublicUdpAt.silent {u u' : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    {next : PublicSourceHistory} {log added : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q q' : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    {events : List RetainedUdpEvent}
    (at_ : PublicUdpAt m u h next log accepted ends owing q tagged) (f : PublicSourceEntry → PublicSourceEntry)
    (keeps : ∀ e, (f e).occ = e.occ ∧ (f e).pos = e.pos) (keepsBoot : KeepsBootstraps f)
    (crossing : PublicUdpCrossing m.udp.log.sends (log ++ added) h)
    (quiet : added.model = [] ∧ added.sends = [] ∧ added.lookups = [])
    (slot : u'.send_error = u.send_error ∧ u'.send_error_at = u.send_error_at)
    (state : PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts
      m.base.udpRows u' (next.ordinary ++ events) next.log.model q' tagged (next.entries.map f) next.lookups next.refusal) :
    PublicUdpAt m u' h (next.next events added (next.entries.map f) next.refusal next.lookups) (log ++ added)
      (accepted.map (PublicUdpOrdinalEntry.mapSource f)) ends owing q' tagged := by
  obtain ⟨model, sends, looks⟩ := quiet
  let after := next.next events added (next.entries.map f) next.refusal next.lookups
  have owes := at_.owing.kept slot
  exact {
    run := by
      obtain ⟨ordinary, ran⟩ := at_.run
      exact ⟨ordinary ++ events, by change next.ordinary ++ events = _; rw [ran, List.append_assoc]⟩
    logged := by change next.log ++ added = _; rw [at_.logged, List.append_assoc]
    quiet := by rw [PublicUdpLog.sends_append, at_.quiet, sends]; rfl
    crossing
    ledger := at_.ledger.map _ (PublicUdpOrdinalEntry.mapSource_stays fun e => (keeps e).1)
    owing := ⟨owes.slot, fun id here => by
      obtain ⟨entry, read, row⟩ := owes.row id here
      exact ⟨_, (List.getElem?_map ..).trans (congrArg _ read), row⟩⟩
    read := at_.read.kept (more := []) (by
      rw [List.map_map, List.append_nil]; rfl)
    lookups := by
      change PublicSourceLookupsLogged _ _ (PublicUdpLog.lookups (next.log ++ added))
      rw [PublicUdpLog.lookups_append]; exact (at_.lookups.map f keeps).more _
    state := by
      change PublicSourceState _ _ _ _ _ (next.ordinary ++ events) (PublicUdpLog.model (next.log ++ added)) _ _ _ _ _
      rw [PublicUdpLog.model_append, model, List.append_nil]; exact state
    aligned := (at_.aligned.source_frame (after := after) f keeps rfl rfl (by
      change PublicUdpLog.sends (next.log ++ added) = _
      rw [PublicUdpLog.sends_append, sends, List.append_nil])).1
    bootstraps := at_.bootstraps.trans (.mapSource accepted keepsBoot)
    noUdpCall := by rw [PublicUdpLog.model_append, model, List.append_nil]; exact at_.noUdpCall }

end StackGlue.Poll
