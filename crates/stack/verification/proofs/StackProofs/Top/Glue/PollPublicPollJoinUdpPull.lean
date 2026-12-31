import StackProofs.Top.Glue.PollPublicPollJoinUdpPullOwed
import StackProofs.Top.Glue.PollPublicPollJoinUdpSilent
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressPull
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome

/-! # UDP's `pull`, whatever is owed or queued

With nothing owed it asks the datagram that the row native code chose sends next. That datagram
may go and stays, or UDP refuses it: it leaves, and the answer says why. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem publicSourceRechecks_sends (c : Cfg) (moved : Nat → Nat) (entries : List PublicSourceEntry) :
    (publicSourceRechecks c moved entries).sends = [] := by
  induction entries with
  | nil => rfl
  | cons e rest ih => rcases e with _ | _ | _ <;> exact ih

/-- A source check passes nothing. -/
theorem PublicUdpCrossing.rechecks {old : List PublicUdpSend} {log : PublicUdpLog} {h : List PublicUdpHistoryItem}
    (before : PublicUdpCrossing old log h) (c : Cfg) (moved : Nat → Nat) (entries : List PublicSourceEntry) :
    PublicUdpCrossing old (log ++ publicSourceRechecks c moved entries) h := by
  induction entries generalizing log with
  | nil => simpa [publicSourceRechecks] using before
  | cons e rest ih =>
    cases e with
    | wildcard _ | bootstrap _ => exact ih before
    | named t =>
      have := ih (before.inside (event := .source (.named (.recheck t.occ t.pos (moved t.pos) t.check
        (t.rechecked c.s4 c.s6 c.addrs).check))) ⟨rfl, rfl, rfl⟩)
      rw [List.append_assoc] at this
      exact this

variable {p : PublicProfile} {m : PublicModel p}

/-- UDP refused the datagram `id` in its answer, which names its row `i` and where it was to go. -/
theorem PublicUdpAt.refuses {u u' : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    {next after : PublicSourceHistory} {log added : PublicUdpLog} {accepted accepted' : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q q' : RunWithConfig}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {id : Nat} {entry : PublicUdpOrdinalEntry}
    {events : List RetainedUdpEvent} {i : Usize} {to_ : addresses.Address}
    (at_ : PublicUdpAt m u h next log accepted ends owing q tagged) (free : u.send_error = none)
    (left : UdpLedgerLeft accepted accepted' id entry)
    (row : i = entry.accepted.slot) (destination : to_ = entry.accepted.to_.remote.address)
    (ordinary : after.ordinary = next.ordinary ++ events) (logged : after.log = next.log ++ added)
    (quiet : added.sends = [])
    (crosses : ∀ {old l crossed}, PublicUdpCrossing old l crossed →
      PublicUdpCrossing old (l ++ added) (crossed ++ [.up (.record (.Unsent i .SourceNotLocal to_))]))
    (slot : u'.send_error = none)
    (lookups : PublicSourceLookupsLogged after.entries after.log.lookups)
    (state : PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts
      m.udpRows u' after.ordinary after.log.model q' tagged' after.entries after.refusal)
    (aligned : PublicUdpOrdinalAlignment accepted' after tagged')
    (noUdpCall : ∀ item ∈ added.model, ¬ UdpUserEvent p.udp item) :
    PublicUdpOn m u' (h ++ [.up (.record (.Unsent i .SourceNotLocal to_))]) := by
  subst row destination
  obtain rfl : owing = none := Option.not_isSome_iff_eq_none.mp (by rw [at_.owing.slot, free]; simp)
  have moved := left.ended at_.ledger (outcome := .refused) trivial
  rw [List.append_assoc] at moved
  have sends := at_.aligned.numbers aligned (by rw [logged, PublicUdpLog.sends_append, quiet, List.append_nil])
  exact ⟨after, log ++ added, accepted', ends ++ [(id, .refused)], none, q', tagged', {
    run := at_.run.more ordinary
    logged := by rw [logged, at_.logged, List.append_assoc]
    quiet := by rw [PublicUdpLog.sends_append, at_.quiet, quiet]; rfl
    crossing := crosses at_.crossing
    ledger := moved
    owing := ⟨by rw [slot]; rfl, fun _ no => nomatch no⟩
    told := by
      rw [← List.append_assoc, logged]
      exact at_.told.free free crosses (by simp) sends rfl (by rw [slot]; rfl)
    read := (at_.read.append (more := [(id, .refused)])
      (added := [.up (.record (.Unsent entry.accepted.slot .SourceNotLocal entry.accepted.to_.remote.address))])
      (.cons ⟨entry, left.at_, .refused⟩ .nil)).kept (more := []) (sends.trans (List.append_nil _).symm)
    lookups, state, aligned
    ledgerKept := at_.ledgerKept.trans left.ledgerKept
    noUdpCall := by
      rw [PublicUdpLog.model_append]
      exact List.forall_mem_append.mpr ⟨at_.noUdpCall, noUdpCall⟩ }⟩

/-- A check of the sources of a row changes neither the datagrams nor what they wait for. -/
private theorem rechecked_keeps (c : Cfg) (i : Usize) (e : PublicSourceEntry) :
    (e.onRow i (·.rechecked c.s4 c.s6 c.addrs)).occ = e.occ ∧ (e.onRow i (·.rechecked c.s4 c.s6 c.addrs)).wait = e.wait :=
  PublicSourceEntry.onRow_keeps (fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_wait _ _ _⟩) e

/-- UDP refused `e`, one of the history's entries, and checked the sources of its row again. -/
theorem PublicUdpAt.refuses_source {u u' : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    {next : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (at_ : PublicUdpAt m u h next log accepted ends owing q tagged) (free : u.send_error = none)
    (slot : u'.send_error = none) {e : PublicSourceEntry} (queued : e ∈ next.entries)
    (state : PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts
      m.udpRows u' next.ordinary next.log.model q tagged
      (publicSourceDropped (cfgWithLive m.base.udpCfg q.live) next.entries e.slot e.pos) next.refusal) :
    PublicUdpOn m u' (h ++ [.up (.record (.Unsent e.slot .SourceNotLocal e.occ.remote))]) := by
  let c := cfgWithLive m.base.udpCfg q.live
  let checks := publicSourceRechecks c (indexLeft e.pos) (publicSourceOthers next.entries e.slot e.pos)
  let added : PublicUdpLog := .source (e.refuseEvent .SourceNotLocal) :: checks
  let after := next.next [] added (publicSourceDropped c next.entries e.slot e.pos) next.refusal
  let mid : PublicSourceHistory := { after with entries := publicSourceLeft next.entries e.slot e.pos }
  have quiet : added.sends = [] := publicSourceRechecks_sends ..
  have model : added.model = [] := (publicSourceRechecks_quiet ..).1
  obtain ⟨id, entry, accepted', place, left, aligned⟩ := at_.aligned.source_leaves (after := mid)
    at_.state.body.ordered queued rfl rfl (by
      change PublicUdpLog.sends (next.log ++ added) = _
      rw [PublicUdpLog.sends_append, quiet, List.append_nil])
  have sent : e.occ.Sends entry.accepted := at_.ledger.holds entry (List.mem_of_getElem? left.at_) _ place
  refine at_.refuses (after := after) (events := []) (added := added) free
    (left.map _ (fun o => (rechecked_keeps c e.slot o).1) ((KeepsBootstraps.rechecked _ _ _).onRow _))
    sent.slot sent.remote rfl rfl quiet ?_ slot ?_ (q' := q) ?_ (aligned.of_source_map (after := after) _ rfl rfl rfl) ?_
  · intro _ _ _ before
    have crossed := (before.passedUp (event := e.refuseEvent .SourceNotLocal)
      (report := .Unsent e.slot .SourceNotLocal e.occ.remote)
      (by cases e <;> rfl) rfl).rechecks c (indexLeft e.pos) (publicSourceOthers next.entries e.slot e.pos)
    rwa [List.append_assoc] at crossed
  · change PublicSourceLookupsLogged _ (PublicUdpLog.lookups (next.log ++ added))
    rw [PublicUdpLog.lookups_append]
    exact ((at_.lookups.left e.slot e.pos).map _ (rechecked_keeps c e.slot)).more _
  · change PublicSourceState _ _ _ _ _ (next.ordinary ++ []) (PublicUdpLog.model (next.log ++ added)) _ _ _ _
    rw [PublicUdpLog.model_append, model, List.append_nil, List.append_nil]; exact state
  · rw [model]; exact fun _ h => nomatch h

local notation "udpOf" => StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst

/-- Every pull returns and passes its answer. -/
theorem PublicUdpOn.pull {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem} (now : U64)
    (on : PublicUdpOn m u h) : ∃ a u', (udpOf).pull u now = ok (a, u') ∧ PublicUdpOn m u' (h ++ pulled a) := by
  have storage := p.storage.udpLayer
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := id on
  have reads := at_.state.body.reads
  obtain ⟨a, u', run, _⟩ := udp_pull_work storage.metas storage.payload storage.rows reads now
  refine ⟨a, u', run, ?_⟩
  rcases Option.eq_none_or_eq_some u.send_error with free | ⟨why, owed⟩
  rotate_left
  · exact on.pull_owed owed run
  obtain ⟨clear, _⟩ := at_.state.body.free free
  have st := at_.state
  rw [clear] at st
  have slot : u'.send_error = u.send_error ∧ u'.send_error_at = u.send_error_at := by
    rw [udp_pull_frame free run]; exact ⟨rfl, rfl⟩
  have emptied : u'.send_error = none := slot.1.trans free
  have still : h ++ pulled (.Nothing : layer.Pulled Ab) = h := List.append_nil h
  -- The pull reported nothing and changed nothing.
  have stays : a = .Nothing → PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg
      m.base.udpFacts m.udpRows u' next.ordinary next.log.model q tagged next.entries none →
      PublicUdpOn m u' (h ++ pulled a) := by
    rintro rfl state
    rw [still]
    exact ⟨_, _, _, _, _, _, _, at_.silent (added := []) (events := []) (fun e => e) (fun _ => ⟨rfl, rfl⟩) .same
      (fun before => by rwa [List.append_nil]) ⟨rfl, rfl, rfl⟩ slot
      (by rw [clear, List.append_nil, List.map_id']; exact state)⟩
  obtain ⟨r, s1, select, idle⟩ := udp_pull_selects laws reads.count free run
  cases r with
  | none =>
    obtain ⟨none_, rfl⟩ := idle rfl
    exact stays none_ (st.with_selection laws select.frame select.count select.rows)
  | some i =>
  obtain ⟨st, k, sends⟩ := st.selected storage select
  cases one : publicSourceAt next.entries i k with
  | false =>
    obtain ⟨none_, state⟩ | ⟨earlier, packet, later, to_, q', split, before, destination, rfl, state⟩ :=
      st.pull_ordinary storage m.base.udpLayer.send_facts free select sends one run
    · exact stays none_ state
    let c := cfgWithLive m.base.udpCfg q.live
    let items : List UdpPullHistoryItem := pulled (.Up (.Unsent i .SourceNotLocal to_))
    let checks := publicSourceRechecks c (indexLeft k) (publicSourceOthers next.entries i k)
    let added : PublicUdpLog := publicLayerLog items ++ checks
    let after := next.next [coldWildcardOrdinaryRefusal m.base.udpCfg q packet .sourceNotLocal] added
      (publicSourceDropped c next.entries i k) next.refusal
    let mid : PublicSourceHistory := { after with entries := publicSourceLeft next.entries i k }
    have quiet : added.sends = [] := by
      rw [PublicUdpLog.sends_append, publicLayerLog_sends]; exact publicSourceRechecks_sends ..
    have read : added.model = items.map PublicUdpHistoryItem.layerEvent := by
      rw [PublicUdpLog.model_append, (publicLayerLog_model _).1, (publicSourceRechecks_quiet ..).1, List.append_nil]
    obtain ⟨id, entry, accepted', _, place, left, aligned⟩ :=
      at_.aligned.packet_leaves (after := mid) split one before rfl rfl (by
        change PublicUdpLog.sends (next.log ++ added) = _
        rw [PublicUdpLog.sends_append, quiet, List.append_nil])
    obtain ⟨row, request, _⟩ := at_.ledger.holds entry (List.mem_of_getElem? left.at_) _ place
    refine at_.refuses (after := after) (added := added) free
      (left.map _ (fun o => (rechecked_keeps c i o).1) ((KeepsBootstraps.rechecked _ _ _).onRow _)) row
      (toAddress_inj (destination.trans (by rw [request]; rfl))) rfl rfl quiet
      ?_ emptied ?_ (q' := q') ?_ (aligned.of_source_map (after := after) _ rfl rfl rfl) ?_
    · intro _ _ _ before
      have crossed := (before.layer items (by simp [items, pulled, PublicUdpHistoryItem.layerEvent])).rechecks c (indexLeft k)
        (publicSourceOthers next.entries i k)
      rwa [List.append_assoc] at crossed
    · change PublicSourceLookupsLogged _ (PublicUdpLog.lookups (next.log ++ added))
      rw [PublicUdpLog.lookups_append]
      exact ((at_.lookups.left i k).map _ (rechecked_keeps c i)).more _
    · change PublicSourceState _ _ _ _ _ _ (PublicUdpLog.model (next.log ++ added)) _ _ _ next.refusal
      rw [PublicUdpLog.model_append, read, clear]; exact state
    · rw [read]; simp [items, pulled, udpRecord_not_user]
  | true =>
    obtain ⟨e, queued, rfl, rfl⟩ := publicSourceAt_iff.mp one
    obtain ⟨none_, state⟩ | ⟨rfl, state⟩ | ⟨rfl, state⟩ := st.pull_entry storage free select queued sends run
    · exact stays none_ state
    · let c := cfgWithLive m.base.udpCfg q.live
      obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c id (publicSourceOn next.entries e.slot)
      rw [still]
      exact ⟨_, _, _, _, _, _, _, at_.silent (q' := q) (events := [])
        (added := publicSourceRechecks c id (publicSourceOn next.entries e.slot)) _ (rechecked_keeps c e.slot)
        ((KeepsBootstraps.rechecked _ _ _).onRow _) (·.rechecks ..)
        ⟨model, publicSourceRechecks_sends .., looks⟩ slot (by rw [clear, List.append_nil]; exact state)⟩
    · exact at_.refuses_source free emptied queued (by rw [clear]; exact state)

#print axioms PublicUdpOn.pull

end StackGlue.Poll
