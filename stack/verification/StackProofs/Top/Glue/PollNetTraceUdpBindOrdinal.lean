import StackProofs.Top.Glue.PollPublicPollJoinUdpLeave
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalPhase

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- Map the original acceptance indices through the selected native bind's
source recheck. Lookup ownership and past reports keep their original IDs. -/
theorem publicUdp_bind_source_ordinal_frame
    {UM U P Rows Addr : Type} {before after : Udp UM U P Rows Addr}
    {prior next : PublicSourceHistory} {accepted : List PublicUdpOrdinalEntry}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    {ended : List (Nat × UdpOutcome)} {owing : Option Nat}
    {crossed added : List PublicUdpHistoryItem}
    (cfg : Cfg) (slot : Usize)
    (aligned : PublicUdpOrdinalAlignment accepted prior tagged)
    (lookups : PublicSourceLookupsLogged prior.entries prior.lookups prior.log.lookups)
    (ledger : UdpLedger accepted ended owing)
    (owed : UdpOrdinaryOwing before accepted prior.refusal owing)
    (terminal : UdpEndsRead accepted ended crossed)
    (entries : next.entries = prior.entries.map (.onRow slot (·.rechecked cfg.s4 cfg.s6 cfg.addrs)))
    (refusal : next.refusal = prior.refusal) (sends : next.log.sends = prior.log.sends)
    (lookupState : next.lookups = prior.lookups) (lookupLog : next.log.lookups = prior.log.lookups)
    (report : after.send_error = before.send_error ∧ after.send_error_at = before.send_error_at)
    (quiet : ∀ item ∈ added, item.finish = none) :
    let recheck : PublicSourceEntry → PublicSourceEntry := .onRow slot (·.rechecked cfg.s4 cfg.s6 cfg.addrs)
    let accepted' := accepted.map (PublicUdpOrdinalEntry.mapSource recheck)
    PublicUdpOrdinalAlignment accepted' next tagged ∧
      PublicUdpOrdinalSourceAlignment accepted' next.queued next.owed ∧
      PublicSourceLookupsLogged next.entries next.lookups next.log.lookups ∧
      UdpLedger accepted' ended owing ∧ UdpOrdinaryOwing after accepted' next.refusal owing ∧
      UdpEndsRead accepted' ended (crossed ++ added) ∧
      ∀ id : Nat, accepted'[id]? = accepted[id]?.map (PublicUdpOrdinalEntry.mapSource recheck) := by
  intro recheck accepted'
  have keeps (e : PublicSourceEntry) : (recheck e).occ = e.occ ∧ (recheck e).pos = e.pos :=
    PublicSourceEntry.onRow_keeps (fun entry => ⟨entry.rechecked_occ .., entry.rechecked_pos ..⟩) e
  obtain ⟨aligned', _, _, atId⟩ := aligned.source_frame recheck keeps entries refusal sends
  have logged : PublicSourceLookupsLogged next.entries next.lookups next.log.lookups := by
    rw [entries, lookupState, lookupLog]
    exact lookups.map recheck keeps
  have ledger' : UdpLedger accepted' ended owing :=
    ledger.map _ (PublicUdpOrdinalEntry.mapSource_stays fun e => (keeps e).1)
  have record : UdpOrdinaryOwing after accepted' next.refusal owing := by
    have read := owed.kept report
    rw [refusal]
    refine ⟨read.slot, fun id owns => ?_⟩
    obtain ⟨entry, at_, row⟩ := read.row id owns
    exact ⟨entry.mapSource recheck, (atId id).trans (congrArg (Option.map _) at_), row⟩
  have terminal' : UdpEndsRead accepted' ended crossed :=
    terminal.kept (more := []) (by rw [List.append_nil, List.map_map]; rfl)
  exact ⟨aligned', aligned'.source_positions, logged, ledger', record, terminal'.quiet quiet, atId⟩

#print axioms publicUdp_bind_source_ordinal_frame

end StackGlue.Poll
