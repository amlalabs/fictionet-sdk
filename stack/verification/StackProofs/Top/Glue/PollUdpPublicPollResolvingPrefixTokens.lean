import StackProofs.Top.Glue.PollUdpPublicPollResolvingPrefixState
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSync
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressNotice

/-! # How the waiting wildcards and their tokens follow the poll's calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

theorem ColdWildcardResolvingFollows.refl (history : ColdWildcardResolvingHistory) :
    ColdWildcardResolvingFollows history history .empty [] [] where
  events := (ColdWildcardEgressEvents.append_empty _).symm
  log := (List.append_nil _).symm
  tokens _ _ h := h
  heads _ _ _ t ht _ pos := ⟨t, ht, rfl, pos⟩
  gone _ _ _ _ h := .inl h

theorem ColdWildcardResolvingFollows.trans {history middle final : ColdWildcardResolvingHistory}
    {added added' : ColdWildcardEgressEvents} {log log' : List ColdWildcardLookupEvent}
    {reports reports' : List TransportReport}
    (first : ColdWildcardResolvingFollows history middle added log reports)
    (next : ColdWildcardResolvingFollows middle final added' log' reports') :
    ColdWildcardResolvingFollows history final (added.append added') (log ++ log') (reports ++ reports') where
  events := by rw [next.events, first.events, ColdWildcardEgressEvents.append_assoc]
  log := by rw [next.log, first.log, List.append_assoc]
  tokens i hop h := first.tokens i hop (next.tokens i hop h)
  heads i hop h t ht slot pos := by
    obtain ⟨t', ht', occ, pos'⟩ := first.heads i hop (next.tokens i hop h) t ht slot pos
    obtain ⟨t'', ht'', occ', pos''⟩ := next.heads i hop h t' ht' (by rw [occ]; exact slot) pos'
    exact ⟨t'', ht'', occ'.trans occ, pos''⟩
  gone t ht pos hop waits := by
    rcases first.gone t ht pos hop waits with stays | failed | unfit
    · obtain ⟨t', ht', occ, pos'⟩ := first.heads _ hop stays t ht rfl pos
      rcases next.gone t' ht' pos' hop (by rw [occ]; exact stays) with h | h | h
      · exact .inl (occ ▸ h)
      · exact .inr (.inl (List.mem_append_right _ (occ ▸ h)))
      · exact .inr (.inr (List.mem_append_right _ h))
    · exact .inr (.inl (List.mem_append_left _ failed))
    · exact .inr (.inr (List.mem_append_left _ unfit))

/-- What one step of the poll did, with the history it left. -/
def ColdWildcardResolvingHistory.FollowedBy (history final : ColdWildcardResolvingHistory)
    (reports : List TransportReport) : Prop :=
  ∃ added lookupAdded, ColdWildcardResolvingFollows history final added lookupAdded reports

theorem ColdWildcardResolvingHistory.FollowedBy.trans {history middle final : ColdWildcardResolvingHistory}
    {reports reports' : List TransportReport} (first : history.FollowedBy middle reports)
    (next : middle.FollowedBy final reports') : history.FollowedBy final (reports ++ reports') := by
  obtain ⟨_, _, first⟩ := first
  obtain ⟨_, _, next⟩ := next
  exact ⟨_, _, first.trans next⟩

theorem ColdWildcardResolvingHistory.followedBy_self (history : ColdWildcardResolvingHistory) :
    history.FollowedBy history [] := ⟨_, _, .refl history⟩

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- `occ` is the first entry of its row and waits for the lookup `hop`. -/
def ColdWildcardResolvingHistory.FirstWaits (history : ColdWildcardResolvingHistory)
    (occ : ColdWildcardOccurrence) (hop : U64) : Prop :=
  history.lookups occ.slot = .resolving hop ∧ ∃ t ∈ history.base.tracked, t.occ = occ ∧ t.pos = 0

/-- A wildcard that waited for a token still does, or Link gave the lookup up, or
a wildcard was reported as too large. -/
theorem ColdWildcardResolvingFollows.waits {history final : ColdWildcardResolvingHistory}
    {added : ColdWildcardEgressEvents} {lookupAdded : List ColdWildcardLookupEvent} {reports : List TransportReport}
    (follows : ColdWildcardResolvingFollows history final added lookupAdded reports)
    {occ : ColdWildcardOccurrence} {hop : U64} (first : history.FirstWaits occ hop) :
    final.FirstWaits occ hop ∨ .failed occ hop ∈ lookupAdded ∨ .udp (.Sent (.Refused .DoesNotFit)) ∈ reports := by
  obtain ⟨waits, t, ht, rfl, pos⟩ := first
  exact (follows.gone t ht pos hop waits).imp_left fun stays => ⟨stays, follows.heads _ hop stays t ht rfl pos⟩

/-- A wildcard that waits for a token afterwards waited for the same one before. -/
theorem ColdWildcardResolvingFollows.waited {history final : ColdWildcardResolvingHistory}
    {added : ColdWildcardEgressEvents} {lookupAdded : List ColdWildcardLookupEvent} {reports : List TransportReport}
    (follows : ColdWildcardResolvingFollows history final added lookupAdded reports) {before after : Socks}
    (start : history.At udp c₀ facts₀ n before) (end_ : final.At udp c₀ facts₀ n after)
    {occ : ColdWildcardOccurrence} {hop : U64} (last : final.FirstWaits occ hop) : history.FirstWaits occ hop := by
  obtain ⟨stays, t', ht', rfl, pos'⟩ := last
  have waits := follows.tokens _ hop stays
  obtain ⟨_, _, _, _, st⟩ := start
  obtain ⟨_, _, _, _, st'⟩ := end_
  obtain ⟨t, ht, slot, pos, _⟩ := st.body.lookupHead _ (by rw [waits]; intro h; cases h)
  obtain ⟨t'', ht'', occ, pos''⟩ := follows.heads _ hop stays t ht slot pos
  obtain rfl := coldWildcard_first_unique st'.body.ordered ht'' ht' (by rw [occ, slot]) pos'' pos'
  exact ⟨waits, t, ht, occ.symm, pos⟩

/-- Frames that arrive change no lookup and no wildcard. -/
theorem ColdWildcardResolvingHistory.followedBy_arrived (history : ColdWildcardResolvingHistory)
    (events : List RetainedUdpEvent) (pulls : List UdpPullHistoryItem) :
    history.FollowedBy
      (history.next ⟨events, pulls, []⟩ history.base.tracked history.base.refusal history.lookups []) [] :=
  ⟨⟨events, pulls, []⟩, [], rfl, rfl, fun _ _ h => h, fun _ _ _ t ht _ pos => ⟨t, ht, rfl, pos⟩,
    fun _ _ _ _ h => .inl h⟩

private theorem drained_resolving {l : ColdWildcardLookup} {token hop : U64}
    (h : (l.fail token).drained = .resolving hop) : l = .resolving hop ∧ hop ≠ token := by
  cases l with
  | none | failed => cases h
  | resolving old =>
    by_cases same_ : old = token
    · simp [ColdWildcardLookup.fail, ColdWildcardLookup.drained, same_] at h
    · simp only [ColdWildcardLookup.fail, same_, ite_false, ColdWildcardLookup.drained,
        ColdWildcardLookup.resolving.injEq] at h
      subst h; exact ⟨rfl, same_⟩

/-- A failed lookup ends exactly the waits for its token. -/
theorem ColdWildcardResolvingLookupRefused.followedBy {now token : U64} {history : ColdWildcardResolvingHistory}
    {tagged : List (Usize × Udp.Host.PendingSend)} {before after : Socks} {failed : List Usize} {reports : List Ab}
    (refused : ColdWildcardResolvingLookupRefused udp c₀ facts₀ n now token history tagged before after failed
      reports) :
    history.FollowedBy
      (history.afterFailedLookup token before.udp.udp.send_error_at before.udp.udp.send_error failed)
      (reports.map .udp) := by
  refine ⟨_, _, rfl, rfl, fun i hop h => (drained_resolving h).1, fun i hop h t ht slot pos => ?_,
    fun t ht pos hop waits => ?_⟩
  · have kept : i ∉ failed := fun gone => by
      have none_ := refused.lookups i
      rw [ite_eq_left gone] at none_
      change ((history.lookups i).fail token).drained = _ at h
      rw [none_] at h; cases h
    refine ⟨t.settled, ?_, rfl, pos⟩
    change _ ∈ coldWildcardHeadsGone failed (history.base.tracked.map (·.settled))
    refine mem_coldWildcardAfterDrops.mpr ?_
    simp only [show t.settled.occ.slot = i from slot, kept, ite_false, Nat.add_zero]
    exact List.mem_map_of_mem ht
  · by_cases same_ : hop = token
    · refine .inr (.inl (List.mem_append_left _ (List.mem_filterMap.mpr ⟨t, ht, ?_⟩)))
      simp only [pos, waits, same_, ite_true]
    · refine .inl ?_
      change ((history.lookups t.occ.slot).fail token).drained = _
      rw [waits]
      simp only [ColdWildcardLookup.fail, same_, ite_false, ColdWildcardLookup.drained]

theorem ColdWildcardResolvingNotices.followedBy {now : U64} {link link' : DrainLink} {ip ip' : DrainIp R MB}
    {history history' : ColdWildcardResolvingHistory} {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
    {before after : Socks} {reports : List Ab}
    (steps : ColdWildcardResolvingNotices tcp udp c₀ facts₀ n now link ip history tagged before
      link' ip' history' tagged' after reports) : history.FollowedBy history' (reports.map .udp) := by
  induction steps with
  | stop _ _ => exact ColdWildcardResolvingHistory.followedBy_self _
  | taken _ _ _ _ ih | notice _ _ _ _ _ _ ih => exact ih
  | failed _ _ _ _ refusals _ _ _ ih => rw [List.map_append]; exact refusals.followedBy.trans ih

theorem ColdWildcardResolvingNoticePhase.followedBy {start final : Stack R MB}
    {history history' : ColdWildcardResolvingHistory} {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
    {before after : Socks} {reports : List Ab}
    (phase : ColdWildcardResolvingNoticePhase tcp udp c₀ facts₀ n start history tagged before
      final history' tagged' after reports) :
    history.FollowedBy history' (reports.map .udp) ∧ history'.AtQueued udp c₀ facts₀ n after tagged' := by
  cases phase with
  | quiet _ at_ => exact ⟨history.followedBy_self, at_⟩
  | drained steps _ => exact ⟨steps.followedBy, steps.at_⟩

/-- The sync drops a waiting wildcard only when it no longer fits. -/
theorem ColdWildcardResolvingSyncCall.followedBy {s : iface.InterfaceOf R MB}
    {history final : ColdWildcardResolvingHistory} {before after : Socks} {reports : List TransportReport}
    (call : ColdWildcardResolvingSyncCall tcp udp c₀ facts₀ n s history before final after reports)
    (initial : history.At udp c₀ facts₀ n before) :
    history.FollowedBy final reports ∧ final.At udp c₀ facts₀ n after := by
  cases call with
  | kept at_ => exact ⟨history.followedBy_self, at_⟩
  | @synced _ pre post _ _ _ _ receipt =>
    refine ⟨⟨_, _, rfl, rfl, fun i hop h => ?_, fun i hop h t ht slot pos => ?_, fun t ht pos hop waits => ?_⟩,
      receipt.at_⟩
    · exact (ColdWildcardLookups.left_some (lookups := history.lookups) (by
        intro none_; rw [show history.lookups.left _ i = _ from h] at none_; cases none_)).2.symm.trans h
    · have none_ := (ColdWildcardLookups.left_some (lookups := history.lookups) (i := i) (by
        intro none_; rw [show history.lookups.left _ i = _ from h] at none_; cases none_)).1
      exact ⟨_, List.mem_map.mpr ⟨t, mem_coldWildcardAfterDrops.mpr (by rw [slot, none_]; exact ht), rfl⟩, rfl, pos⟩
    · rcases receipt.accounted initial ht with ⟨_, _, _, failed, _⟩ | ⟨d, k, _, here, _, report, _⟩ |
        ⟨_, _, _, _, stays⟩
      · rw [waits] at failed; cases failed
      · refine .inr (.inr (List.mem_map.mpr ⟨_, List.mem_append_right _ ?_, rfl⟩))
        have member : d ∈ post := List.mem_of_mem_filter (List.mem_of_getElem? here)
        rw [← report]
        exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨d, member, rfl⟩, rfl⟩
      · exact .inl ((stays pos).trans waits)

/-- A pull drops a waiting wildcard only when it no longer fits. -/
theorem ColdWildcardResolvingTransportsPulled.followedBy {tick : U64}
    {history final : ColdWildcardResolvingHistory} {before after : Socks} {reports : List TransportReport}
    (pulled : ColdWildcardResolvingTransportsPulled tcp udp c₀ facts₀ n tick history before final after reports) :
    history.FollowedBy final reports := by
  obtain ⟨tcpReads, _, _, _, _, ⟨_, _, rfl, _, rfl⟩ | ⟨_, reads, last, done, rfl⟩⟩ := pulled.calls
  · exact ⟨.empty, [], (ColdWildcardEgressEvents.append_empty _).symm, (List.append_nil _).symm, fun _ _ h => h,
      fun _ _ _ t ht _ pos => ⟨t, ht, rfl, pos⟩, fun _ _ _ _ h => .inl h⟩
  · obtain ⟨_, _, _, _, _, totals⟩ := done.trace
    obtain ⟨ordinary, ordinaryEq⟩ := totals.ordinary
    have pulls := totals.pulls
    have wildcards := totals.wildcards
    refine ⟨⟨ordinary, (reads ++ [last]).flatMap fun r => r.source.ordinaryItems r.answer,
      (reads ++ [last]).flatMap (·.logItems)⟩, _, ?_, totals.log, fun i hop h => ?_,
      fun i hop h => totals.heads i (by
        intro none_; cases h.symm.trans none_),
      fun t ht pos hop waits => ?_⟩
    · dsimp only [ColdWildcardResolvingHistory.pullAt] at ordinaryEq pulls wildcards
      change (⟨final.base.events.ordinary, final.base.events.pulls, final.base.events.wildcards⟩ :
        ColdWildcardEgressEvents) = _
      rw [ordinaryEq, pulls, wildcards]; rfl
    · rcases totals.lookups i with stays | ⟨none_, _⟩
      · exact stays.symm.trans h
      · cases h.symm.trans none_
    · by_cases fits : ∀ r ∈ reads, ∀ occ, occ.slot = t.occ.slot → r.source ≠ .queued occ
      · exact .inl (done.waits _ hop waits fits).1
      · push Not at fits
        obtain ⟨r, hr, occ, _, queued⟩ := fits
        have answers := totals.answers r (List.mem_append_left _ hr)
        rw [queued] at answers
        refine .inr (.inr (List.mem_append_right _ (List.mem_map.mpr ⟨_, ?_, rfl⟩)))
        exact List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, by rw [answers]⟩

/-- With no SEND error owed, no wildcard's refusal is, and no lookup is left that
had failed. -/
theorem ColdWildcardResolvingHistory.At.settled {history : ColdWildcardResolvingHistory} {set : Socks}
    (at_ : history.At udp c₀ facts₀ n set) (free : set.udp.udp.send_error = none) :
    history.base.refusal = none ∧ ∀ i hop, history.lookups i ≠ .failed hop := by
  obtain ⟨_, _, _, _, st⟩ := at_
  refine ⟨?_, st.lookupSound free⟩
  cases refusal : history.base.refusal with
  | none => rfl
  | some r =>
    have owes := st.body.report; rw [refusal] at owes
    have := owes.1; rw [free] at this; cases this

/-- The whole pull phase: the history it left, and nothing owed. -/
theorem ColdWildcardResolvingPullPhase.followedBy {start final : iface.InterfaceOf R MB}
    {history last : ColdWildcardResolvingHistory} {tagged : List (Usize × Udp.Host.PendingSend)}
    {before after : Socks} {quiet : Bool} {reports : List TransportReport}
    (phase : ColdWildcardResolvingPullPhase tcp udp c₀ facts₀ n start history tagged before quiet final last after
      reports) :
    history.FollowedBy last reports ∧ last.At udp c₀ facts₀ n after ∧ after.udp.udp.send_error = none := by
  obtain ⟨notice, _, transport, _, _, _, sync⟩ := phase
  obtain ⟨follows, at_⟩ := sync.followedBy transport.at_
  refine ⟨(notice.followedBy.1.trans transport.followedBy).trans follows, at_, ?_⟩
  cases sync with
  | kept _ => exact transport.free
  | synced _ receipt => rw [receipt.table.fields]

#print axioms ColdWildcardResolvingFollows.trans
#print axioms ColdWildcardResolvingFollows.waits
#print axioms ColdWildcardResolvingFollows.waited
#print axioms ColdWildcardResolvingSyncCall.followedBy
#print axioms ColdWildcardResolvingPullPhase.followedBy

end StackGlue.Poll
