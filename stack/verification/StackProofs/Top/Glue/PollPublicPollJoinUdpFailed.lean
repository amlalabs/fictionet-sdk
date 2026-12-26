import StackProofs.Top.Glue.PollPublicPollJoinUdpLeave
import StackProofs.Top.Glue.PollPublicPollJoinUdpReturns

/-! # UDP's failed lookup, and what a scan of the rows does to the numbers

A scan takes at most one datagram, whose lookup had failed. Its report then fills the
native slot. IP was asked nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem publicSourceLeftLogs_sends (first : List PublicSourceDrop) :
    PublicUdpLog.sends (first.flatMap (·.leftLog)) = [] := by
  induction first with
  | nil => rfl
  | cons d rest ih =>
    rw [List.flatMap_cons, PublicUdpLog.sends_append, ih, List.append_nil]
    obtain ⟨_, _, _ | ⟨_ | _⟩, _ | _⟩ := d <;> rfl

theorem publicSourceLookupFailures_sends (entries : List PublicSourceEntry) (lookups : ColdWildcardLookups)
    (token : U128) : (publicSourceLookupFailures entries lookups token).sends = [] := by
  unfold publicSourceLookupFailures PublicUdpLog.sends
  rw [List.filterMap_filterMap]
  refine List.filterMap_eq_nil_iff.mpr fun e _ => ?_
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- The notices that a lookup failed passed nothing. -/
theorem PublicUdpCrossing.lookupFailures {old : List PublicUdpSend} {log : PublicUdpLog} {h : List PublicUdpHistoryItem}
    (before : PublicUdpCrossing old log h) (entries : List PublicSourceEntry) (lookups : ColdWildcardLookups)
    (token : U128) : PublicUdpCrossing old (log ++ publicSourceLookupFailures entries lookups token) h := by
  have each : ∀ event ∈ publicSourceLookupFailures entries lookups token,
      ∃ occ hop, event = .lookup (.failed occ hop) := by
    intro event member
    obtain ⟨e, _, is⟩ := List.mem_filterMap.mp member
    split at is
    · split at is
      · split at is
        · exact ⟨_, _, (Option.some.inj is).symm⟩
        · cases is
      · cases is
    · cases is
  generalize publicSourceLookupFailures entries lookups token = events at each
  induction events generalizing log with
  | nil => rwa [List.append_nil]
  | cons event rest ih =>
    obtain ⟨occ, hop, rfl⟩ := each event List.mem_cons_self
    have := ih (before.inside (event := .lookup (.failed occ hop)) trivial) fun e he =>
      each e (List.mem_cons_of_mem _ he)
    rwa [List.append_assoc, List.singleton_append] at this

/-- What a scan took leaves two events, and nothing passed. -/
theorem PublicUdpCrossing.expiredDrops {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {n : Usize}
    {u u' : Udp UM U P Rows Addr} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {first : List PublicSourceDrop}
    {old : List PublicUdpSend} {log : PublicUdpLog}
    {h : List PublicUdpHistoryItem} (before : PublicUdpCrossing old log h)
    (scan : PublicSourceScan mem n u u' entries lookups first entries' lookups') :
    PublicUdpCrossing old (log ++ first.flatMap (·.leftLog)) h := by
  cases scan with
  | occupied | nothing => rwa [List.flatMap_nil, List.append_nil]
  | took d _ drop =>
    have token := drop.token
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    obtain ⟨_, _, occ, _⟩ := d
    cases occ with
    | none => rwa [show PublicSourceDrop.leftLog _ = [] from rfl, List.append_nil]
    | some occ =>
      obtain ⟨hop, rfl, _⟩ := token
      cases occ with
      | wildcard o => exact before.expired (event := .wildcard (.unsentRefusal o .AddressUnreachable6)) rfl
      | named o => exact before.expired (event := .named (.unsent o .AddressUnreachable6)) rfl
      | bootstrap o => exact before.expired (event := .bootstrap (.unsent o .AddressUnreachable6)) rfl

section Ledger

variable {UM U P Rows Addr : Type}

/-- The ledger after a scan. The datagram it took is owed its report, in its own entry or
in the slot. -/
theorem UdpLedger.scanned {mem : memory.Memory UM U P Rows Addr} {n : Usize}
    {u u' : Udp UM U P Rows Addr} {history after : PublicSourceHistory}
    {entries' : List PublicSourceEntry} {lookups lookups' : ColdWildcardLookups} {drops : List PublicSourceDrop}
    {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)} {owing : Option Nat}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)} (ledger : UdpLedger accepted ended owing)
    (owes : UdpOrdinaryOwing u accepted history.refusal owing)
    (aligned : PublicUdpOrdinalAlignment accepted history tagged)
    (ordered : history.entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos)
    (idle : u.send_error = none → history.refusal = none)
    (scan : PublicSourceScan mem n u u' history.entries lookups drops entries' lookups')
    (tags : PublicSourceTagsLeft tagged drops tagged')
    (entries : after.entries = entries'.map (·.settled))
    (refusal : after.refusal = publicSourceRefusalAfter history.refusal drops)
    (sends : after.log.sends = history.log.sends) :
    ∃ accepted' owing', PublicUdpOrdinalAlignment accepted' after tagged' ∧ UdpLedger accepted' ended owing' ∧
      UdpOrdinaryOwing u' accepted' after.refusal owing' ∧ UdpLedgerKept accepted accepted' := by
  -- The slot was looked at and nothing was taken.
  have still : drops = [] → entries' = history.entries → tagged' = tagged → u' = u →
      ∃ accepted' owing', PublicUdpOrdinalAlignment accepted' after tagged' ∧ UdpLedger accepted' ended owing' ∧
        UdpOrdinaryOwing u' accepted' after.refusal owing' ∧ UdpLedgerKept accepted accepted' := by
    rintro rfl rfl rfl rfl
    have same_ : after.refusal = history.refusal := refusal
    refine ⟨_, owing, (aligned.source_frame (·.settled) (fun e => ⟨e.settled_occ, e.settled_pos⟩) entries same_
      sends).1, ledger.map _ (PublicUdpOrdinalEntry.mapSource_stays fun e => e.settled_occ),
      ⟨by rw [same_]; exact owes.slot, fun id here => ?_⟩,
      .mapSource accepted .settled⟩
    obtain ⟨entry, read, row⟩ := owes.row id here
    exact ⟨_, (List.getElem?_map ..).trans (congrArg _ read), row⟩
  cases scan with
  | occupied _ same_ => cases tags; exact still rfl rfl rfl same_
  | nothing _ _ same_ => cases tags; exact still rfl rfl rfl same_
  | took d free drop frame =>
    have clear := idle free
    obtain rfl : owing = none := Option.not_isSome_iff_eq_none.mp (by rw [owes.slot, free]; simp)
    rw [clear] at refusal
    rw [publicSourceLeft_map_settled] at entries
    let mid : PublicSourceHistory := { after with refusal := history.refusal }
    cases tags with
    | entry named =>
      rename_i occ
      obtain ⟨e, queued, slot, pos, rfl⟩ := publicSourceOccAt_some (drop.occ.symm.trans named)
      obtain ⟨id, entry, next, place, left, next_⟩ :=
        aligned.source_leaves (after := mid) ordered queued pos (by rw [slot]; exact entries) rfl sends
      have filled : after.refusal = some (e.occ, .AddressUnreachable6) := by
        rw [refusal]; change d.occ.map _ = _; rw [named]; rfl
      have done := next_.set_owed (after := after) left.left clear e.occ .AddressUnreachable6 rfl filled rfl
      exact ⟨_, none, done.1, by simpa using left.move ledger (.owes e.occ .AddressUnreachable6 (by
          have held := ledger.holds entry (List.mem_iff_getElem?.mpr ⟨_, left.at_⟩) _ place
          cases e <;> exact held)),
        ⟨by rw [filled]; simp, fun _ no => nomatch no⟩,
        left.ledgerKept.trans (UdpLedgerKept.set_cleared _ left.left rfl rfl)⟩
    | packet plain split head =>
      have front : publicSourceAt history.entries d.slot 0 = false := by
        rw [← publicSourceOccAt_isSome, ← drop.occ, plain]; rfl
      have empty : after.refusal = none := by rw [refusal]; change d.occ.map _ = _; rw [plain]; rfl
      obtain ⟨id, entry, next, pos, place, left, next_⟩ :=
        aligned.packet_leaves (after := mid) front split head entries rfl sends
      have moved := left.move ledger
        (.slot (ledger.queued_free left.at_ left.queued))
      rw [list_set_same left.left, List.append_nil] at moved
      refine ⟨next, some id, next_.of_same rfl (empty.trans clear.symm) rfl, moved,
        ⟨by rw [empty, frame]; rfl, fun id' here => ?_⟩, left.ledgerKept⟩
      obtain rfl := Option.some.inj here
      have row : d.slot = entry.accepted.slot :=
        (ledger.holds entry (List.mem_iff_getElem?.mpr ⟨_, left.at_⟩) _ place).1
      refine ⟨_, left.left, ?_⟩
      rw [frame]; exact row

end Ledger

variable {p : PublicProfile} {m : PublicModel p}
local notation "udpOf" => StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst

/-- A lookup that failed is noticed by every row that waits for it. -/
theorem PublicUdpOn.failed {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem} (now : U64) (token : U128)
    (on : PublicUdpOn m u h) :
    ∃ u', (udpOf).LayerInst.failed_v6 u now token = ok u' ∧ PublicUdpOn m u' (h ++ [.failed token.val]) := by
  have laws := udpRowsOkOfLawful p.storage.udpLayer.rows
  obtain ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := on
  obtain ⟨u', run⟩ := udp_failed_v6_returns laws at_.state.body.reads now token
  refine ⟨u', run, ?_⟩
  obtain ⟨marked, drops, entries', lookups', q', tagged', _, scan, tags, state⟩ :=
    at_.state.failed_v6 laws (now := now) run
  let added : PublicUdpLog := publicLayerLog [.failed token.val] ++
    publicSourceLookupFailures next.entries next.lookups token ++ drops.flatMap (·.leftLog)
  let after := next.next (retainedFailedV6 token :: publicSourceRefillEvents drops) added
    (entries'.map (·.settled)) (publicSourceRefusalAfter next.refusal drops) lookups'
  have sends : after.log.sends = next.log.sends := by
    change PublicUdpLog.sends (next.log ++ added) = _
    simp only [added, PublicUdpLog.sends_append, publicLayerLog_sends, publicSourceLookupFailures_sends,
      publicSourceLeftLogs_sends, List.append_nil]
  have model : after.log.model = next.log.model ++ [PublicUdpHistoryItem.layerEvent (.failed token.val)] := by
    change PublicUdpLog.model (next.log ++ added) = _
    simp only [added, PublicUdpLog.model_append, publicSourceLookupFailures_model, publicSourceLeftLogs_model,
      List.append_nil, (publicLayerLog_model _).1]
    rfl
  -- The packets that waited for it are marked. No place changes.
  have marks := at_.aligned.packets fun packet =>
    { packet with resolution := packet.resolution.recordFailure token.val }
  have ledger := at_.ledger.map _ (PublicUdpOrdinalEntry.mapPacket_stays
    (f := fun packet => { packet with resolution := packet.resolution.recordFailure token.val })
    fun _ => ⟨rfl, rfl⟩)
  obtain ⟨accepted', owing', aligned, ledger', owes, bootScan⟩ := ledger.scanned (u := { u with rows := marked })
    (after := after) ⟨at_.owing.slot, fun id here => by
      obtain ⟨entry, read, row⟩ := at_.owing.row id here
      exact ⟨_, (List.getElem?_map ..).trans (congrArg _ read), row⟩⟩
    marks at_.state.body.ordered (fun free => (at_.state.body.free free).1) scan tags rfl rfl sends
  have bootMap : UdpLedgerKept accepted (accepted.map (PublicUdpOrdinalEntry.mapPacket fun packet =>
      { packet with resolution := packet.resolution.recordFailure token.val })) :=
    .map accepted (fun ⟨_, _, queued, _⟩ t' is_ => by
      rcases queued with _ | _ | _ <;> exact ⟨t', is_, rfl, .inl rfl⟩) fun ⟨_, _, queued, _⟩ _ => by
      rcases queued with _ | _ | _ <;> rfl
  refine ⟨after, log ++ added, accepted', ends, owing', q', tagged', {
    run := at_.run.more rfl (.append (first := [retainedFailedV6 token]) (.none rfl)
      (.none (publicSourceRefillEvents_unset drops)))
    logged := by change next.log ++ added = _; rw [at_.logged, List.append_assoc]
    quiet := by
      simp only [added, PublicUdpLog.sends_append, at_.quiet, publicLayerLog_sends, publicSourceLookupFailures_sends,
        publicSourceLeftLogs_sends, List.append_nil]
    crossing := by
      have crossed := ((at_.crossing.layer [.failed token.val] (by simp)).lookupFailures next.entries next.lookups
        token).expiredDrops scan
      rw [List.append_assoc, List.append_assoc] at crossed
      change PublicUdpCrossing _ (log ++ added) _
      rw [show added = _ from List.append_assoc ..]
      exact crossed
    ledger := ledger'
    owing := owes
    read := by
      simpa using (at_.read.kept (more := []) (by
        rw [aligned.sends, sends, at_.aligned.sends, List.append_nil])).append (more := [])
        (added := [.failed token.val]) .nil
    lookups := ?_
    state := by rw [model]; exact state
    aligned
    ledgerKept := (at_.ledgerKept.trans bootMap).trans bootScan
    noUdpCall := by
      rw [PublicUdpLog.model_append]
      refine List.forall_mem_append.mpr ⟨at_.noUdpCall, fun item hi => ?_⟩
      simp only [added, PublicUdpLog.model_append, publicSourceLookupFailures_model, publicSourceLeftLogs_model,
        List.append_nil, (publicLayerLog_model _).1] at hi
      obtain rfl := List.mem_singleton.mp hi
      exact id }⟩
  have lost : PublicSourceLookupsLogged next.entries (fun i => (next.lookups i).fail token) next.log.lookups :=
    fun i hop some_ => at_.lookups i hop (by rw [← ColdWildcardLookup.fail_hop token]; exact some_)
  change PublicSourceLookupsLogged (entries'.map (·.settled)) lookups' (PublicUdpLog.lookups (next.log ++ added))
  rw [PublicUdpLog.lookups_append]
  refine PublicSourceLookupsLogged.more ?_ _
  rw [scan.left.1, scan.left.2]; exact (lost.drops _).settled

#print axioms UdpLedger.scanned
#print axioms PublicUdpOn.failed

end StackGlue.Poll
