import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressPullOther
import StackProofs.Top.Glue.PollPublicPollJoinUdpPullOwed
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressPull
import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllRows

/-! # UDP's `pull`, whatever is owed or queued

With nothing owed it asks the first datagram of the row native code chose. That datagram
may go and stays, or UDP refuses it: it leaves, and the answer says why. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem publicSourceRechecks_sends (c : Cfg) (back : Nat) (entries : List PublicSourceEntry) :
    (publicSourceRechecks c back entries).sends = [] := by
  induction entries with
  | nil => rfl
  | cons e rest ih => rcases e with _ | _ | _ | ⟨_ | _ | _, _⟩ <;> exact ih

/-- A source check passes nothing. -/
theorem PublicUdpCrossing.rechecks {log : PublicUdpLog} {h : List PublicUdpHistoryItem}
    (before : PublicUdpCrossing log h) (c : Cfg) (back : Nat) (entries : List PublicSourceEntry) :
    PublicUdpCrossing (log ++ publicSourceRechecks c back entries) h := by
  induction entries generalizing log with
  | nil => simpa [publicSourceRechecks] using before
  | cons e rest ih =>
    cases e with
    | wildcard _ | bootstrap _ => exact ih before
    | late occ pos =>
      cases occ with
      | wildcard _ | bootstrap _ => exact ih before
      | named occ =>
        have := ih (before.inside (event := .source (.named (.recheck occ pos (pos - back) .Held
          (ExplicitUdpTracked.rechecked c.s4 c.s6 c.addrs ⟨occ, pos, .Held⟩).check))) ⟨rfl, rfl, rfl⟩)
        rw [List.append_assoc] at this
        exact this
    | named t =>
      have := ih (before.inside (event := .source (.named (.recheck t.occ t.pos (t.pos - back) t.check
        (t.rechecked c.s4 c.s6 c.addrs).check))) ⟨rfl, rfl, rfl⟩)
      rw [List.append_assoc] at this
      exact this

variable {p : PublicProfile} {m : PublicModel p}

/-- The pull reported nothing: the checks of some entries may be new. -/
theorem PublicUdpAt.silent {u u' : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    {next : PublicSourceHistory} {log added : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (at_ : PublicUdpAt m u h next log accepted ends owing q tagged) (f : PublicSourceEntry → PublicSourceEntry)
    (keeps : ∀ e, (f e).occ = e.occ ∧ (f e).pos = e.pos) (crossing : PublicUdpCrossing (log ++ added) h)
    (quiet : added.model = [] ∧ added.sends = [] ∧ added.lookups = [])
    (slot : u'.send_error = u.send_error ∧ u'.send_error_at = u.send_error_at)
    (state : PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts
      m.base.udpRows u' next.ordinary next.log.model q tagged (next.entries.map f) next.lookups next.refusal) :
    PublicUdpOn m u' h := by
  obtain ⟨model, sends, looks⟩ := quiet
  let after := next.next [] added (next.entries.map f) next.refusal next.lookups
  have owes := at_.owing.kept slot
  refine ⟨after, log ++ added, accepted.map (PublicUdpOrdinalEntry.mapSource f), ends, owing, q, tagged, {
    run := by
      obtain ⟨ordinary, ran⟩ := at_.run
      exact ⟨ordinary, by change next.ordinary ++ [] = _; rw [List.append_nil, ran]⟩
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
      change PublicSourceState _ _ _ _ _ (next.ordinary ++ []) (PublicUdpLog.model (next.log ++ added)) _ _ _ _ _
      rw [PublicUdpLog.model_append, model, List.append_nil, List.append_nil]; exact state
    aligned := (at_.aligned.source_frame (after := after) f keeps rfl rfl (by
      change PublicUdpLog.sends (next.log ++ added) = _
      rw [PublicUdpLog.sends_append, sends, List.append_nil])).1 }⟩

/-- UDP refused the datagram `id` in its answer. -/
theorem PublicUdpAt.refuses {u u' : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    {next after : PublicSourceHistory} {log added : PublicUdpLog} {accepted accepted' : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q q' : RunWithConfig}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {id : Nat} {entry : PublicUdpOrdinalEntry}
    {events : List RetainedUdpEvent} {why : fictionet_interface_datagrams_with_ports.SendRefusal}
    (at_ : PublicUdpAt m u h next log accepted ends owing q tagged) (free : u.send_error = none)
    (left : UdpLedgerLeft accepted accepted' id entry)
    (ordinary : after.ordinary = next.ordinary ++ events) (logged : after.log = next.log ++ added)
    (quiet : added.sends = [])
    (crossing : PublicUdpCrossing (log ++ added) (h ++ [.up (.record (.Sent (.Refused why)))]))
    (slot : u'.send_error = none)
    (lookups : PublicSourceLookupsLogged after.entries after.lookups after.log.lookups)
    (state : PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts
      m.base.udpRows u' after.ordinary after.log.model q' tagged' after.entries after.lookups after.refusal)
    (aligned : PublicUdpOrdinalAlignment accepted' after tagged') :
    PublicUdpOn m u' (h ++ [.up (.record (.Sent (.Refused why)))]) := by
  obtain rfl : owing = none := Option.not_isSome_iff_eq_none.mp (by rw [at_.owing.slot, free]; simp)
  have moved := left.move at_.ledger (.ended none (.inl rfl) (.refused why) trivial)
  have same_ : ({ entry with queued := none, reportOwed := none } : PublicUdpOrdinalEntry) =
      { entry with queued := none } := by
    have := at_.ledger.queued_free left.at_ left.queued
    obtain ⟨_, _, _, _⟩ := entry; cases this; rfl
  rw [same_, list_set_same left.left, List.append_assoc] at moved
  obtain ⟨before, ran⟩ := at_.run
  exact ⟨after, log ++ added, accepted', ends ++ [(id, .refused why)], none, q', tagged', {
    run := ⟨before ++ events, by rw [ordinary, ran, List.append_assoc]⟩
    logged := by rw [logged, at_.logged, List.append_assoc]
    quiet := by rw [PublicUdpLog.sends_append, at_.quiet, quiet]; rfl
    crossing
    ledger := moved
    owing := ⟨by rw [slot]; rfl, fun _ no => nomatch no⟩
    read := (at_.read.append (more := [(id, .refused why)]) (added := [.up (.record (.Sent (.Refused why)))])
      (.cons ⟨entry, left.at_, .refused why⟩ .nil)).kept (more := added.sends) (by
        rw [aligned.sends, logged, PublicUdpLog.sends_append, at_.aligned.sends])
    lookups, state, aligned }⟩

/-- UDP refused the wildcard or named source `e`, first on its row. `event` is what the
log says of it. -/
theorem PublicUdpAt.refuses_source {u u' : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    {next : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (at_ : PublicUdpAt m u h next log accepted ends owing q tagged) (free : u.send_error = none)
    (slot : u'.send_error = none) {e : PublicSourceEntry} (queued : e ∈ next.entries) (head : e.pos = 0)
    {event : PublicSourceEvent} {why : fictionet_interface_datagrams_with_ports.SendRefusal}
    (report : event.passedUp = some (.Sent (.Refused why)))
    (state : PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg m.base.udpFacts
      m.base.udpRows u' next.ordinary next.log.model q tagged
      (publicSourceDropped (cfgWithLive m.base.udpCfg q.live) next.entries e.slot)
      (next.lookups.set e.slot .none) next.refusal) :
    PublicUdpOn m u' (h ++ [.up (.record (.Sent (.Refused why)))]) := by
  let c := cfgWithLive m.base.udpCfg q.live
  let g := PublicSourceEntry.onRow e.slot (·.rechecked c.s4 c.s6 c.addrs)
  have keeps : ∀ e, (g e).occ = e.occ ∧ (g e).pos = e.pos :=
    PublicSourceEntry.onRow_keeps fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_pos _ _ _⟩
  let added : PublicUdpLog := .source event :: publicSourceRechecks c 1 (publicSourceBehind next.entries e.slot)
  let after := next.next [] added (publicSourceDropped c next.entries e.slot) next.refusal
    (next.lookups.set e.slot .none)
  have sends : after.log.sends = next.log.sends := by
    change PublicUdpLog.sends (next.log ++ ([.source event] ++ publicSourceRechecks c 1 _)) = _
    rw [PublicUdpLog.sends_append, PublicUdpLog.sends_append, publicSourceRechecks_sends, List.append_nil]
    exact List.append_nil _
  obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind next.entries e.slot)
  let mid : PublicSourceHistory :=
    { after with entries := publicSourceLeft (next.entries.map (·.settled)) e.slot }
  obtain ⟨id, entry, accepted', _, left, aligned⟩ :=
    at_.aligned.source_leaves (after := mid) at_.state.body.ordered queued head rfl rfl sends
  refine at_.refuses (after := after) (events := []) (added := added) free (left.map g fun e => (keeps e).1) rfl rfl
    (publicSourceRechecks_sends ..) ?_ slot ?_ (q' := q) ?_ (aligned.of_source_map (after := after) g rfl rfl rfl)
  · have crossed := (at_.crossing.passedUp report).rechecks c 1 (publicSourceBehind next.entries e.slot)
    rw [List.append_assoc] at crossed
    exact crossed
  · change PublicSourceLookupsLogged _ _ (PublicUdpLog.lookups (next.log ++ added))
    rw [PublicUdpLog.lookups_append]
    exact ((at_.lookups.settled.left e.slot).map g keeps).more _
  · have same_ : after.log.model = next.log.model := by
      change PublicUdpLog.model (next.log ++ ([.source event] ++ publicSourceRechecks c 1 _)) = _
      rw [PublicUdpLog.model_append, PublicUdpLog.model_append, model, List.append_nil]
      exact List.append_nil _
    rw [same_]
    change PublicSourceState _ _ _ _ _ (next.ordinary ++ []) _ _ _ _ _ _
    rw [List.append_nil]; exact state

local notation "udpOf" => StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst

/-- Every pull returns and passes its answer. -/
theorem PublicUdpOn.pull {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem} (now : U64)
    (on : PublicUdpOn m u h) : ∃ a u', (udpOf).pull u now = ok (a, u') ∧ PublicUdpOn m u' (h ++ pulled a) := by
  have storage := p.storage.udpLayer
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := id on
  have reads := at_.state.body.reads
  obtain ⟨a, u', run⟩ := udp_pull_returns (Lawful.of_chain storage.metas) laws reads at_.state.notUnfit now
  refine ⟨a, u', run, ?_⟩
  rcases Option.eq_none_or_eq_some u.send_error with free | ⟨why, owed⟩
  rotate_left
  · exact on.pull_owed owed run
  obtain ⟨clear, _⟩ := at_.state.body.free free
  have st := at_.state
  rw [clear] at st
  obtain ⟨s1, r, select⟩ := udp_select_run laws reads.count now
  obtain ⟨fields, _⟩ := udp_idle_pull_queues storage st.body.config reads.views reads.count free select run
  have slot : u'.send_error = u.send_error ∧ u'.send_error_at = u.send_error_at := by
    rw [fields]; exact ⟨rfl, rfl⟩
  have emptied : u'.send_error = none := slot.1.trans free
  have settles : ∀ e : PublicSourceEntry, e.settled.occ = e.occ ∧ e.settled.pos = e.pos := fun e =>
    ⟨e.settled_occ, e.settled_pos⟩
  -- The pull reported nothing, and at most forgot a source chosen by an earlier prepare.
  have stays : a = .Nothing → PublicSourceState p.udp.fictionet_layer_udpmemoryMemoryInst m.base.udpCfg
      m.base.udpFacts m.base.udpRows u' next.ordinary next.log.model q tagged (next.entries.map (·.settled))
      next.lookups none → PublicUdpOn m u' (h ++ pulled a) := by
    rintro rfl state
    rw [show h ++ pulled (.Nothing : layer.Pulled Ab) = h from List.append_nil h]
    exact at_.silent (added := []) (·.settled) settles (by rw [List.append_nil]; exact at_.crossing) ⟨rfl, rfl, rfl⟩
      slot (by rw [clear]; exact state)
  cases r with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((udp_pull_of_no_sender free select).symm.trans run)
    exact stays rfl (st.with_selection laws select.frame select.count select.rows)
  | some i =>
  cases front : publicSourceAt next.entries i 0 with
  | false =>
    obtain ⟨none_, state⟩ | ⟨earlier, packet, later, model, q', split, first_, answer, state⟩ :=
      st.pull_ordinary storage m.base.udpLayer.send_facts free front select run
    · exact stays none_ state
    · obtain ⟨why, rfl⟩ : ∃ why, a = .Up (.Sent (.Refused why)) := by
        rcases answer with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
      let c := cfgWithLive m.base.udpCfg q.live
      let g := PublicSourceEntry.onRow i (·.rechecked c.s4 c.s6 c.addrs)
      have keeps : ∀ e, (g e).occ = e.occ ∧ (g e).pos = e.pos :=
        PublicSourceEntry.onRow_keeps fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_pos _ _ _⟩
      let items : List UdpPullHistoryItem := pulled (.Up (.Sent (.Refused why)))
      let added : PublicUdpLog := publicLayerLog items ++
        publicSourceRechecks c 1 (publicSourceBehind next.entries i)
      let after := next.next [coldWildcardOrdinaryRefusal m.base.udpCfg q packet model] added
        (publicSourceDropped c next.entries i) next.refusal next.lookups
      obtain ⟨noItems, looks⟩ := publicSourceRechecks_quiet c 1 (publicSourceBehind next.entries i)
      have sends : after.log.sends = next.log.sends := by
        change PublicUdpLog.sends (next.log ++ added) = _
        simp only [added, PublicUdpLog.sends_append, publicLayerLog_sends, publicSourceRechecks_sends,
          List.append_nil]
      let mid : PublicSourceHistory :=
        { after with entries := publicSourceLeft (next.entries.map (·.settled)) i }
      obtain ⟨id, entry, accepted', _, _, left, aligned⟩ :=
        at_.aligned.packet_leaves (after := mid) front split first_ rfl rfl sends
      refine at_.refuses (after := after) (added := added) free (left.map g fun e => (keeps e).1) rfl rfl
        (by simp only [added, PublicUdpLog.sends_append, publicLayerLog_sends, publicSourceRechecks_sends, List.append_nil])
        ?_ emptied ?_ (q' := q') ?_ (aligned.of_source_map (after := after) g rfl rfl rfl)
      · have crossed := (at_.crossing.layer items (by simp [items, pulled])).rechecks c 1 (publicSourceBehind next.entries i)
        rw [List.append_assoc] at crossed
        exact crossed
      · have dropped := (at_.lookups.settled.left i).map g keeps
        rw [ColdWildcardLookups.set_idle (st.body.ordinary_idle front)] at dropped
        change PublicSourceLookupsLogged _ _ (PublicUdpLog.lookups (next.log ++ added))
        rw [PublicUdpLog.lookups_append]; exact dropped.more _
      · have same_ : after.log.model = next.log.model ++ items.map PublicUdpHistoryItem.layerEvent := by
          change PublicUdpLog.model (next.log ++ added) = _
          simp only [added, PublicUdpLog.model_append, noItems, List.append_nil, (publicLayerLog_model _).1]
        rw [same_]
        change PublicSourceState _ _ _ _ _ _ _ _ _ _ _ next.refusal
        rw [clear]; exact state
  | true =>
    obtain ⟨e, queued, rfl, head⟩ := publicSourceAt_iff.mp front
    cases e with
    | bootstrap t =>
      obtain ⟨none_, state⟩ | ⟨fits, rfl, _, state⟩ := st.pull_bootstrap storage free queued head select run
      · exact stays none_ state
      · exact at_.refuses_source free emptied queued head
          (event := .bootstrap (.refuse t.occ (if fits then .SourceNotLocal else .DoesNotFit))) rfl
          (by rw [clear]; exact state)
    | late occ pos =>
      obtain rfl : pos = 0 := head
      obtain ⟨none_, state⟩ | ⟨rfl, _, state⟩ := st.pull_late storage free queued select run
      · exact stays none_ state
      · exact at_.refuses_source free emptied queued rfl (event := occ.refuseEvent .DoesNotFit)
          (by cases occ <;> rfl) (by rw [clear]; exact state)
    | named t =>
      obtain ⟨_, _, _, ⟨none_, _, _, _, _, state⟩ | ⟨rfl, _, _, state⟩ | ⟨why, rfl, _, state⟩⟩ :=
        st.pull_named storage free queued head select run
      · exact stays none_ state
      · let c := cfgWithLive m.base.udpCfg q.live
        have keeps := PublicSourceEntry.onRow_keeps (i := t.occ.slot)
          (g := (·.rechecked c.s4 c.s6 c.addrs)) fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_pos _ _ _⟩
        obtain ⟨model, looks⟩ := publicSourceRechecks_quiet c 0 (publicSourceOn next.entries t.occ.slot)
        rw [show h ++ pulled (.Nothing : layer.Pulled Ab) = h from List.append_nil h]
        refine at_.silent (added := publicSourceRechecks c 0 (publicSourceOn next.entries t.occ.slot))
          (fun e => PublicSourceEntry.onRow t.occ.slot (·.rechecked c.s4 c.s6 c.addrs) e.settled)
          (fun e => ⟨(keeps _).1.trans e.settled_occ, (keeps _).2.trans e.settled_pos⟩)
          (at_.crossing.rechecks ..) ⟨model, publicSourceRechecks_sends .., looks⟩ slot ?_
        rw [clear, ← Function.comp_def, ← List.map_map]; exact state
      · exact at_.refuses_source free emptied queued head (event := .named (.refuse t.occ why)) rfl
          (by rw [clear]; exact state)
    | wildcard t =>
      obtain ⟨none_, state⟩ | ⟨none_, _, _, state⟩ | ⟨rfl, _, state⟩ :=
        st.pull_wildcard storage free queued head select run
      · exact stays none_ state
      · exact stays none_ state
      · exact at_.refuses_source free emptied queued head (event := .refuseWildcard t.occ 0 .DoesNotFit) rfl
          (by rw [clear]; exact state)

#print axioms PublicUdpOn.pull

end StackGlue.Poll
