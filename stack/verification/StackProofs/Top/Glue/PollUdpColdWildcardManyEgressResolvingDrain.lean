import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingFailed
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingPull
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolutionDrain

/-! # The socket layer's `failed_v6` while cold wildcards wait

After UDP's `failed_v6` the socket layer pulls until no SEND error is owed. Each
wildcard whose lookup failed leaves its queue in one native scan, and the next
pull hands up its `AddressUnreachable6` for its row. Wildcards that wait for
another token stay where they are. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The lookup once every failed first entry has left. -/
def ColdWildcardLookup.drained : ColdWildcardLookup → ColdWildcardLookup
  | .failed _ => .none
  | other => other

/-- The wildcards that stop waiting when `token` fails, in tracker order. -/
def coldWildcardLookupFailures (tracked : List ColdWildcardTracked) (lookups : ColdWildcardLookups)
    (token : U64) : List ColdWildcardLookupEvent :=
  tracked.filterMap fun t =>
    if t.pos = 0 then
      match lookups t.occ.slot with
      | .resolving hop => if hop = token then some (.failed t.occ hop) else none
      | _ => none
    else none

section ResolvingDrain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The report for a wildcard whose lookup failed, as native `pull` hands it up. -/
abbrev coldWildcardUnreachable (occ : ColdWildcardOccurrence) : Ab :=
  .IpResult (some occ.slot) (.Refused .AddressUnreachable6)

/-- One scan of the table: the state after it, what it logged, and where each
failed wildcard went. -/
private theorem refill_step {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups} {log : List ColdWildcardLookupEvent}
    (ordered : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    (logged : ColdWildcardLookupsLogged tracked lookups log)
    (refill : ColdWildcardResolvingRefill mem c₀ facts₀ n u u' l h q tagged tracked lookups) :
    ∃ (added : ColdWildcardEgressEvents) (lookupAdded : List ColdWildcardLookupEvent)
      (q' : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend))
      (tracked' : List ColdWildcardTracked) (lookups' : ColdWildcardLookups)
      (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)),
      ColdWildcardManyResolvingState mem c₀ facts₀ n u' (l ++ added.ordinary) (h ++ added.pulls) q' tagged'
        tracked' lookups' refusal ∧
      ColdWildcardLookupsLogged tracked' lookups' (log ++ lookupAdded) ∧
      (∀ i, (lookups' i).drained = (lookups i).drained) ∧
      ∀ t ∈ tracked, t.pos = 0 → ∀ hop, lookups t.occ.slot = .failed hop →
        (∃ t' ∈ tracked', t'.occ = t.occ ∧ t'.pos = 0 ∧ lookups' t.occ.slot = .failed hop) ∨
        (refusal = some (t.occ, .AddressUnreachable6) ∧
          .unsentRefusal t.occ .AddressUnreachable6 ∈ added.wildcards ∧ .refused t.occ hop ∈ lookupAdded) := by
  cases refill with
  | empty noneFailed frame state =>
    refine ⟨.empty, [], q, tagged, tracked, lookups, none, ?_, by simpa using logged, fun _ => rfl,
      fun t _ _ hop failed => (state.lookupSound (by rw [frame]) _ hop failed).elim⟩
    simpa [ColdWildcardEgressEvents.empty] using state
  | wildcard before after occ phase hop split_ was first left frame state =>
    subst split_
    have kept := ColdWildcardHeadsKept.left (before := before) (after := after) (occ := occ) (phase := phase)
      lookups id fun _ => ⟨rfl, rfl⟩
    refine ⟨⟨[], [], [.unsentRefusal occ .AddressUnreachable6]⟩, [.refused occ hop], q, tagged,
      (before ++ after).map (·.behindHead occ.slot), lookups.set occ.slot .none, some (occ, .AddressUnreachable6), ?_,
      kept.logged (logged.set_none _) _, fun i => ?_, fun t ht pos hop' failed => ?_⟩
    · simpa using state
    · by_cases eq : i = occ.slot
      · rw [eq, ColdWildcardLookups.set_same, was]; rfl
      · rw [ColdWildcardLookups.set_other _ eq]
    · by_cases eq : t.occ.slot = occ.slot
      · have behind := coldWildcard_behind_head ordered rfl
        have same_ : t = ⟨occ, 0, phase⟩ := by
          rcases List.mem_append.mp ht with h | h
          · have := behind t (List.mem_append_left _ h) eq; omega
          · rcases List.mem_cons.mp h with h | h
            · exact h
            · have := behind t (List.mem_append_right _ h) eq; omega
        subst same_
        obtain rfl := ColdWildcardLookup.failed.inj (was.symm.trans failed)
        exact .inr ⟨rfl, List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl⟩
      · have stays : lookups.set occ.slot .none t.occ.slot = lookups t.occ.slot := ColdWildcardLookups.set_other _ eq
        obtain ⟨t', ht', occ', pos'⟩ := kept t.occ.slot (by rw [stays, failed]; intro h; cases h) t ht rfl pos
        exact .inl ⟨t', ht', occ', pos', stays.trans failed⟩
  | ordinary i packet token earlier later inside first untracked split_ head failed_ other frame state =>
    have kept : ColdWildcardHeadsKept tracked (tracked.map (·.behindHead i)) lookups := by
      intro j _ t ht slot pos
      refine ⟨_, List.mem_map_of_mem ht, ColdWildcardTracked.behindHead_slot i t, ?_⟩
      unfold ColdWildcardTracked.behindHead
      rw [ite_eq_right fun h => by rw [coldWildcardAt_iff.mpr ⟨t, ht, h, pos⟩] at untracked; cases untracked]
      exact pos
    refine ⟨⟨[coldWildcardRefillEvent], [], []⟩, [], _, _, _, lookups, none, by simpa using state,
      kept.logged logged _, fun _ => rfl, fun t ht pos hop failed => .inl ?_⟩
    obtain ⟨t', ht', occ', pos'⟩ := kept t.occ.slot (by rw [failed]; intro h; cases h) t ht rfl pos
    exact ⟨t', ht', occ', pos', failed⟩

/-- Pull every owed report. Each wildcard whose lookup had failed is reported. -/
theorem coldWildcardResolving_report_drain {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {u out : UdpState} {tick : U64}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (run : UdpSendErrorDrain mem tick u out)
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups} {log : List ColdWildcardLookupEvent}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal)
    (logged : ColdWildcardLookupsLogged tracked lookups log) :
    ∃ (reports : List Ab) (added : ColdWildcardEgressEvents) (lookupAdded : List ColdWildcardLookupEvent)
      (q' : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)) (tracked' : List ColdWildcardTracked),
      UdpSendErrorDrainReports mem tick u out reports ∧ out.send_error = none ∧
      ColdWildcardManyResolvingState mem c₀ facts₀ n out (l ++ added.ordinary) (h ++ added.pulls) q' tagged'
        tracked' (fun i => (lookups i).drained) none ∧
      ColdWildcardLookupsLogged tracked' (fun i => (lookups i).drained) (log ++ lookupAdded) ∧
      (∀ occ why, refusal = some (occ, why) → .IpResult (some occ.slot) (.Refused why) ∈ reports ∧
        .drainUnsentRefusal occ why (.IpResult (some occ.slot) (.Refused why)) ∈ added.wildcards) ∧
      ∀ t ∈ tracked, t.pos = 0 → ∀ hop, lookups t.occ.slot = .failed hop →
        coldWildcardUnreachable t.occ ∈ reports ∧
        .unsentRefusal t.occ .AddressUnreachable6 ∈ added.wildcards ∧
        .drainUnsentRefusal t.occ .AddressUnreachable6 (coldWildcardUnreachable t.occ) ∈ added.wildcards ∧
        .refused t.occ hop ∈ lookupAdded := by
  induction run generalizing l h q tagged tracked lookups log refusal with
  | @done u empty =>
    have noRefusal : refusal = none := by
      cases refusal with
      | none => rfl
      | some r => have := st.body.report.1; rw [empty] at this; cases this
    subst noRefusal
    have sound := st.lookupSound empty
    have same_ : (fun i => (lookups i).drained) = lookups := funext fun i => by
      cases l : lookups i with
      | failed hop => exact (sound i hop l).elim
      | none | resolving _ => rfl
    exact ⟨[], .empty, [], q, tagged, tracked, .done empty, empty,
      by rw [same_]; simpa [ColdWildcardEgressEvents.empty] using st, by rw [same_]; simpa using logged,
      fun _ _ impossible => (by cases impossible), fun t _ _ hop failed => (sound _ hop failed).elim⟩
  | @step u mid out why _ owed once _ ih =>
    obtain ⟨_, actual⟩ := pull_once_to_pull mem once
    obtain ⟨rfl, atRow, l₁, h₁, q₁, wcLog₁, taken, refill⟩ := st.pull_send_error rows [] owed actual
    obtain ⟨more, moreLookups, q₂, tagged₂, tracked₂, lookups₂, refusal₂, st₂, logged₂, drained, went⟩ :=
      refill_step st.body.ordered logged refill
    obtain ⟨reports, later, laterLookups, q₃, tagged₃, tracked₃, native, empty, st₃, logged₃, owes, each⟩ :=
      ih st₂ logged₂
    simp only [drained] at st₃ logged₃
    obtain ⟨first, lEq, hEq, reported⟩ : ∃ first : ColdWildcardEgressEvents, l₁ = l ++ first.ordinary ∧
        h₁ = h ++ first.pulls ∧ ∀ occ why', refusal = some (occ, why') →
          (.IpResult (some u.send_error_at) (.Refused why) : Ab) = .IpResult (some occ.slot) (.Refused why') ∧
          .drainUnsentRefusal occ why' (.IpResult (some occ.slot) (.Refused why')) ∈ first.wildcards := by
      cases taken with
      | wildcard occ slot _ _ =>
        refine ⟨⟨[], [], [.drainUnsentRefusal occ why (.IpResult (some occ.slot) (.Refused why))]⟩,
          by simp, by simp, fun occ' why' same_ => ?_⟩
        cases same_
        exact ⟨by rw [slot], List.mem_singleton.mpr rfl⟩
      | ordinary _ _ =>
        exact ⟨⟨[coldWildcardDeliverEvent (ipSendRefusalOf why)], _, []⟩, rfl, rfl,
          fun _ _ impossible => by cases impossible⟩
    subst lEq hEq
    refine ⟨_ :: reports, (first.append more).append later, moreLookups ++ laterLookups, q₃, tagged₃, tracked₃,
      .ipRefusal owed atRow once actual native, empty,
      by simpa only [ColdWildcardEgressEvents.append, List.append_assoc] using st₃,
      by simpa only [List.append_assoc] using logged₃, fun occ why' same_ => ?_, fun t ht pos hop failed => ?_⟩
    · obtain ⟨report, event⟩ := reported occ why' same_
      exact ⟨by rw [← report]; exact List.mem_cons_self,
        List.mem_append_left _ (List.mem_append_left _ event)⟩
    · rcases went t ht pos hop failed with ⟨t', ht', occ', pos', failed'⟩ | ⟨refused, unsent, logs⟩
      · rw [← occ'] at failed'
        obtain ⟨a, b, c, d⟩ := each t' ht' pos' hop failed'
        rw [occ'] at a b c d
        exact ⟨List.mem_cons_of_mem _ a, List.mem_append_right _ b, List.mem_append_right _ c,
          List.mem_append_right _ d⟩
      · obtain ⟨report, event⟩ := owes _ _ refused
        exact ⟨List.mem_cons_of_mem _ report, List.mem_append_left _ (List.mem_append_right _ unsent),
          List.mem_append_right _ event, List.mem_append_left _ logs⟩

end ResolvingDrain

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The socket layer's `failed_v6`: UDP's, then native pulls until no SEND error
is owed. Every wildcard that waited for `token`, or whose lookup had failed
before, left its queue, and its `AddressUnreachable6` was pulled for its row.
Every other lookup stays. -/
theorem coldWildcardResolving_socket_failed_v6_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Sockets} {tick token : U64} {history : ColdWildcardResolvingHistory}
    (run : (socketUpper tcp udp).failed_v6 before tick token = ok after)
    (initial : history.At udp c₀ facts₀ n before) :
    ∃ (failed : UdpState) (reports : List Ab) (added : ColdWildcardEgressEvents)
      (lookupAdded : List ColdWildcardLookupEvent) (tracked : List ColdWildcardTracked),
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
        udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp tick token = ok failed ∧
      UdpSendErrorDrainReports udp.fictionet_layer_udpmemoryMemoryInst tick failed after.udp.udp reports ∧
      after.udp.udp.send_error = none ∧
      (history.next added tracked none (fun i => ((history.lookups i).fail token).drained)
        (coldWildcardLookupFailures history.base.tracked history.lookups token ++ lookupAdded)).At
        udp c₀ facts₀ n after ∧
      ∀ t ∈ history.base.tracked, t.pos = 0 → ∀ hop, (history.lookups t.occ.slot).fail token = .failed hop →
        .IpResult (some t.occ.slot) (.Refused .AddressUnreachable6) ∈ reports ∧
        .unsentRefusal t.occ .AddressUnreachable6 ∈ added.wildcards ∧
        .drainUnsentRefusal t.occ .AddressUnreachable6
          (.IpResult (some t.occ.slot) (.Refused .AddressUnreachable6)) ∈ added.wildcards ∧
        .refused t.occ hop ∈ lookupAdded := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨failed, _, step, drain, count⟩ := socket_failed_v6_fields tcp udp entries run
  obtain ⟨named, logged, q, tagged, st⟩ := initial
  have count' := count.trans named
  have failedLog : ColdWildcardLookupsLogged history.base.tracked (fun i => (history.lookups i).fail token)
      (history.log ++ coldWildcardLookupFailures history.base.tracked history.lookups token) := by
    intro i hop some_
    rw [ColdWildcardLookup.fail_hop] at some_
    obtain ⟨t, ht, slot, pos, source, event⟩ := logged i hop some_
    exact ⟨t, ht, slot, pos, source, List.mem_append_left _ event⟩
  cases st.failed_v6 storage.rows step with
  | owed _ _ _ marked =>
    obtain ⟨reports, added, lookupAdded, q', tagged', tracked', native, empty, state, log, _, each⟩ :=
      coldWildcardResolving_report_drain rows drain marked failedLog
    refine ⟨failed, reports, (⟨[retainedFailedV6 token], [.failed token.val], []⟩ : ColdWildcardEgressEvents).append
      added, lookupAdded, tracked', step, native, empty, ⟨count', by
        simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, List.append_assoc] using log,
        q', tagged', ?_⟩, ?_⟩
    · simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
        ColdWildcardEgressEvents.append, List.append_assoc] using state
    · simpa only [ColdWildcardEgressEvents.append, List.nil_append] using each
  | free _ _ _ _ refill =>
    have ordered : (history.base.tracked.map (·.settled)).Pairwise
        fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos := List.pairwise_map.mpr st.body.ordered
    obtain ⟨more, moreLookups, q₂, tagged₂, tracked₂, lookups₂, refusal₂, st₂, logged₂, drained, went⟩ :=
      refill_step ordered
        ((ColdWildcardHeadsKept.settled history.base.tracked _).logged failedLog []) refill
    rw [List.append_nil] at logged₂
    obtain ⟨reports, later, laterLookups, q', tagged', tracked', native, empty, state, log, owes, each⟩ :=
      coldWildcardResolving_report_drain rows drain st₂ logged₂
    simp only [drained] at state log
    refine ⟨failed, reports, ((⟨[retainedFailedV6 token], [.failed token.val], []⟩ : ColdWildcardEgressEvents).append
      more).append later, moreLookups ++ laterLookups, tracked', step, native, empty, ⟨count', by
        simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, List.append_assoc] using log,
        q', tagged', ?_⟩, fun t ht pos hop lost => ?_⟩
    · simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
        ColdWildcardEgressEvents.append, List.append_assoc] using state
    · rcases went t.settled (List.mem_map_of_mem ht) pos hop lost with
        ⟨t', ht', occ', pos', lost'⟩ | ⟨refused, unsent, logs⟩
      · rw [← occ'] at lost'
        obtain ⟨a, b, c, d⟩ := each t' ht' pos' hop lost'
        rw [occ'] at a b c d
        exact ⟨a, List.mem_append_right _ b, List.mem_append_right _ c, List.mem_append_right _ d⟩
      · obtain ⟨report, event⟩ := owes _ _ refused
        exact ⟨report, List.mem_append_left _ (List.mem_append_right _ unsent), List.mem_append_right _ event,
          List.mem_append_left _ logs⟩

#print axioms coldWildcardResolving_report_drain
#print axioms coldWildcardResolving_socket_failed_v6_of_run

end StackGlue.Poll
