import StackProofs.Top.Glue.PollPublicPollJoinUdpLeave
import UdpLayer.Top.Returns

/-! # UDP's failed lookup, and the number of the datagram it takes

`queue_failed_v6` takes at most one datagram, whose lookup had failed. Its report then fills the
native slot. IP was asked nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The notices that a lookup failed passed nothing. -/
theorem PublicUdpCrossing.lookupFailures {old : List PublicUdpSend} {log : PublicUdpLog} {h : List PublicUdpHistoryItem}
    (before : PublicUdpCrossing old log h) (entries : List PublicSourceEntry) (token : U128) :
    PublicUdpCrossing old (log ++ publicSourceLookupFailures entries token) h := by
  unfold publicSourceLookupFailures
  generalize entries.filter _ = failed
  induction failed generalizing log with
  | nil => rwa [List.map_nil, List.append_nil]
  | cons e rest ih =>
    have := ih (before.inside (event := .lookup (.failed e.occ token)) trivial)
    rwa [List.append_assoc, List.singleton_append] at this

/-- The datagram whose lookup had failed left its queue, and nothing passed. -/
theorem PublicUdpCrossing.lost {old : List PublicUdpSend} {log : PublicUdpLog} {h : List PublicUdpHistoryItem}
    (before : PublicUdpCrossing old log h) (lost : PublicSourceLost) : PublicUdpCrossing old (log ++ lost.log) h := by
  cases lost with
  | nothing | packet => exact (List.append_nil log).symm ▸ before
  | entry e hop => exact before.expired (e.unsent_refused .AddressUnreachable6)

section Ledger

variable {UM U P Rows Addr : Type}

/-- The ledger after `queue_failed_v6`. The datagram it took is owed its report, in its own entry or
in the slot. -/
theorem UdpLedger.scanned {u u' : Udp UM U P Rows Addr} {history after : PublicSourceHistory}
    {lost : PublicSourceLost} {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {owing : Option Nat} {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {log : PublicUdpLog}
    (ledger : UdpLedger accepted ended owing) (owes : UdpOrdinaryOwing u accepted history.refusal owing)
    (told : UdpTooLongTold u accepted log ended owing)
    (aligned : PublicUdpOrdinalAlignment accepted history tagged)
    (ordered : history.entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos)
    (idle : u.send_error = none → history.refusal = none)
    (scan : PublicSourceScan u u' history.entries tagged lost tagged')
    (entries : after.entries = lost.entries history.entries) (refusal : after.refusal = lost.refusal history.refusal)
    (sends : after.log.sends = history.log.sends) :
    ∃ accepted' owing', PublicUdpOrdinalAlignment accepted' after tagged' ∧ UdpLedger accepted' ended owing' ∧
      UdpOrdinaryOwing u' accepted' after.refusal owing' ∧ UdpTooLongTold u' accepted' log ended owing' ∧
      UdpLedgerKept accepted accepted' := by
  have empty (free : u.send_error = none) : owing = none :=
    Option.not_isSome_iff_eq_none.mp (by rw [owes.slot, free]; simp)
  -- The datagram that a failed lookup took is not too long.
  have still {accepted' owing'} (free : u.send_error = none) (owed : u'.send_error = some .AddressUnreachable6)
      (now : PublicUdpOrdinalAlignment accepted' after tagged') : UdpTooLongTold u' accepted' log ended owing' := by
    simpa using told.free free (items := []) (ends := []) (fun below => by rwa [List.append_nil]) (fun _ => List.not_mem_nil)
      (aligned.numbers now sends) rfl (by rw [owed]; rfl)
  cases scan with
  | nothing same_ =>
    subst same_
    exact ⟨accepted, owing, aligned.of_same entries refusal sends, ledger, by rw [refusal]; exact owes, told, .refl _⟩
  | @entry e _ free owed queued _ =>
    obtain rfl := empty free
    let middle : PublicSourceHistory := { after with refusal := history.refusal }
    obtain ⟨id, entry, next, place, left, aligned⟩ :=
      aligned.source_leaves (after := middle) ordered queued entries rfl sends
    have ⟨owes, _, _, _⟩ :=
      aligned.set_owed (after := after) left.left (idle free) e.occ .AddressUnreachable6 rfl refusal rfl
    have sent : e.occ.Sends entry.accepted := ledger.holds entry (List.mem_of_getElem? left.at_) _ place
    exact ⟨_, none, owes, by simpa using left.move ledger (.owes e.occ .AddressUnreachable6 sent),
      ⟨by rw [refusal, owed]; rfl, fun _ no => nomatch no⟩, still free owed owes,
      left.ledgerKept.trans (.set _ left.left (fun _ => rfl) fun _ => nofun)⟩
  | packet free owed at_ split ordinary place =>
    obtain rfl := empty free
    have none_ : after.refusal = none := refusal
    obtain ⟨id, entry, next, _, queued, left, aligned⟩ :=
      aligned.packet_leaves (after := after) split ordinary place entries (none_.trans (idle free).symm) sends
    have row := (ledger.holds entry (List.mem_of_getElem? left.at_) _ queued).1
    refine ⟨next, some id, aligned, left.slot ledger, ⟨by rw [none_, owed]; rfl, fun _ here => ?_⟩, still free owed aligned,
      left.ledgerKept⟩
    obtain rfl := Option.some.inj here
    exact ⟨_, left.left, at_.trans row⟩

end Ledger

variable {p : PublicProfile} {m : PublicModel p}
local notation "udpOf" => StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst

/-- A lookup that failed is noticed by every datagram that waits for it. -/
theorem PublicUdpOn.failed {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem} (now : U64) (token : U128)
    (on : PublicUdpOn m u h) :
    ∃ u', (udpOf).LayerInst.failed_v6 u now token = ok u' ∧ PublicUdpOn m u' (h ++ [.failed token.val]) := by
  have storage := p.storage.udpLayer
  obtain ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := on
  obtain ⟨u', run, _⟩ :=
    udp_failed_v6_reads storage.metas storage.payload storage.rows at_.state.body.reads now token
  refine ⟨u', run, ?_⟩
  obtain ⟨rows', lost, q', tagged', scan, state⟩ := at_.state.failed_v6 storage (now := now) run
  let added : PublicUdpLog :=
    publicLayerLog [.failed token.val] ++ publicSourceLookupFailures next.entries token ++ lost.log
  let marked : PublicSourceHistory := { next with entries := next.entries.map (·.failLookup token) }
  let after := next.next (retainedFailedV6 token :: lost.events) added (lost.entries marked.entries)
    (lost.refusal next.refusal)
  obtain ⟨failModel, failSends⟩ := publicSourceLookupFailures_quiet next.entries token
  have addedSends : added.sends = [] := by
    simp only [added, PublicUdpLog.sends_append, publicLayerLog_sends, failSends, lost.log_quiet.2, List.append_nil]
  have addedModel : added.model = [PublicUdpHistoryItem.layerEvent (.failed token.val)] := by
    simp only [added, PublicUdpLog.model_append, failModel, lost.log_quiet.1, List.append_nil,
      (publicLayerLog_model _).1]
    rfl
  have sends : after.log.sends = next.log.sends := by
    change PublicUdpLog.sends (next.log ++ added) = _
    rw [PublicUdpLog.sends_append, addedSends, List.append_nil]
  -- What waited for the token is marked. No place changes.
  let mark (packet : Udp.Host.PendingSend) : Udp.Host.PendingSend :=
    { packet with resolution := packet.resolution.recordFailure token.val }
  have marks := (at_.aligned.packets mark).of_source_map (after := marked) (·.failLookup token) rfl rfl rfl
  have ledger := (at_.ledger.map _ (PublicUdpOrdinalEntry.mapPacket_stays (f := mark) fun _ => ⟨rfl, rfl⟩)).map _
    (PublicUdpOrdinalEntry.mapSource_stays (f := (·.failLookup token)) fun e => e.withWait_occ _)
  have kept : UdpLedgerKept accepted ((accepted.map (PublicUdpOrdinalEntry.mapPacket mark)).map
      (PublicUdpOrdinalEntry.mapSource (·.failLookup token))) :=
    .trans (.map accepted (fun entry t' is_ => ⟨t', (entry.mapPacket_source mark) ▸ is_, rfl, .inl rfl⟩)
      fun entry => entry.mapPacket_place mark) (.mapSource _ (.failLookup token))
  have crosses {old l crossed} (before : PublicUdpCrossing old l crossed) :
      PublicUdpCrossing old (l ++ added) (crossed ++ [.failed token.val]) := by
    have passed := ((before.layer [.failed token.val] (by simp [PublicUdpHistoryItem.layerEvent])).lookupFailures next.entries
        token).lost lost
    rw [List.append_assoc, List.append_assoc] at passed
    rw [show added = _ from List.append_assoc ..]
    exact passed
  have told := (at_.told.map (u' := { u with rows := rows' }) (PublicUdpOrdinalEntry.mapPacket mark) (fun _ => ⟨rfl, rfl⟩) crosses
    (by simp) rfl).source (·.failLookup token)
  obtain ⟨accepted', owing', aligned, ledger', owes, told, moved⟩ :=
      ledger.scanned (u := { u with rows := rows' }) (history := marked) (after := after)
    ⟨at_.owing.slot, fun id here => by
      obtain ⟨entry, read, row⟩ := at_.owing.row id here
      exact ⟨(entry.mapPacket mark).mapSource (·.failLookup token), by rw [List.getElem?_map, List.getElem?_map, read]; rfl, row⟩⟩
    told marks (List.pairwise_map.mpr (by simpa using at_.state.body.ordered)) (fun free => (at_.state.body.free free).1)
    scan rfl rfl sends
  exact ⟨after, log ++ added, accepted', ends, owing', q', tagged', {
    run := at_.run.more rfl
    logged := by change next.log ++ added = _; rw [at_.logged, List.append_assoc]
    quiet := by rw [PublicUdpLog.sends_append, at_.quiet, addedSends]; rfl
    crossing := crosses at_.crossing
    ledger := ledger'
    owing := owes
    told
    read := by
      simpa using (at_.read.kept (more := []) (by
        rw [aligned.sends, sends, at_.aligned.sends, List.append_nil])).append (more := [])
        (added := [.failed token.val]) .nil
    lookups := by
      change PublicSourceLookupsLogged _ (PublicUdpLog.lookups (next.log ++ added))
      rw [PublicUdpLog.lookups_append]
      exact ((at_.lookups.failed token).lost lost).more _
    state := by
      change PublicSourceState _ _ _ _ _ _ (PublicUdpLog.model (next.log ++ added)) _ _ _ _
      rw [PublicUdpLog.model_append, addedModel]; exact state
    aligned
    ledgerKept := (at_.ledgerKept.trans kept).trans moved
    noUdpCall := by
      rw [PublicUdpLog.model_append, addedModel]
      exact List.forall_mem_append.mpr ⟨at_.noUdpCall, fun _ here => List.mem_singleton.mp here ▸ id⟩ }⟩

#print axioms UdpLedger.scanned
#print axioms PublicUdpOn.failed

end StackGlue.Poll
