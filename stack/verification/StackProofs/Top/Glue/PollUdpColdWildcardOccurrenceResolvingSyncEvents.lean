import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingSyncAlignment
import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceipt

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

private def removedEvents (live : UdpLiveCfg) (tracked : List ColdWildcardTracked)
    (removal : ColdWildcardSyncRemoval) : List ColdWildcardEvent :=
  match tracked[removal.index]? with
  | none => []
  | some t => (⟨removal, t, 0, removal.drain.answer t.occ.slot⟩ : ColdWildcardOccurrenceSyncReceipt).events live

private def dropEvents (live : UdpLiveCfg) (earlier drops : List ColdWildcardManyDrop)
    (drain : ColdWildcardSyncDrain) (e : ColdWildcardManyDrop × Nat) : List ColdWildcardEvent :=
  match e.1.occ with
  | none => []
  | some occ =>
      drain.pick
        [.unsentRefusal occ .AddressUnreachable6, .drainUnsentRefusal occ .AddressUnreachable6 e.1.report]
        [.syncDropUnfit occ (coldWildcardGone (earlier ++ drops.take e.2) e.1.slot) live]

private theorem dropEvents_second (live : UdpLiveCfg) (earlier drops : List ColdWildcardManyDrop) :
    drops.zipIdx.flatMap (dropEvents live earlier drops .second) = coldWildcardDropEvents live earlier drops := by
  induction drops generalizing earlier with
  | nil => rfl
  | cons first rest ih =>
      rw [List.zipIdx_cons', List.flatMap_cons, List.flatMap_map, coldWildcardDropEvents, ← ih (earlier ++ [first])]
      congr 1
      · cases h : first.occ <;> simp [dropEvents, h, ColdWildcardSyncDrain.pick]
      · apply List.flatMap_congr
        intro e _
        cases h : e.1.occ <;> simp [dropEvents, h, ColdWildcardSyncDrain.pick, List.append_assoc]

private theorem dropEvents_first (live : UdpLiveCfg) (drops : List ColdWildcardManyDrop) :
    drops.zipIdx.flatMap (dropEvents live [] drops .first) = coldWildcardFailedEvents drops := by
  unfold coldWildcardFailedEvents
  conv_rhs => rw [← List.zipIdx_map_fst 0 drops]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro e _
  cases h : e.1.occ <;> simp [dropEvents, h, ColdWildcardSyncDrain.pick]

private theorem flatMap_filterMap {α β γ : Type} (f : α → Option β) (g : β → List γ) (items : List α) :
    (items.filterMap f).flatMap g = items.flatMap (fun item => (f item).elim [] g) := by
  induction items with
  | nil => rfl
  | cons first rest ih => cases h : f first <;> simp [h, ih]

private theorem removedEvents_drain {live : UdpLiveCfg} {tracked : List ColdWildcardTracked}
    {earlier drops : List ColdWildcardManyDrop} {drain : ColdWildcardSyncDrain}
    (owner : ∀ (k : Nat) (d : ColdWildcardManyDrop), drops[k]? = some d →
      d.occ = coldWildcardOccAt tracked d.slot (coldWildcardGone (earlier ++ drops.take k) d.slot) ∧
        d.report = drain.answer d.slot) :
    (coldWildcardRemovedBy tracked drain earlier drops).flatMap (removedEvents live tracked) =
      drops.zipIdx.flatMap (dropEvents live earlier drops drain) := by
  unfold coldWildcardRemovedBy
  rw [flatMap_filterMap]
  apply List.flatMap_congr
  intro e member
  obtain ⟨occ, report⟩ := owner e.2 e.1 (List.mem_zipIdx_iff_getElem?.mp member)
  rw [coldWildcardOccAt_eq_index] at occ
  cases matched : coldWildcardIndexAt tracked e.1.slot (coldWildcardGone (earlier ++ drops.take e.2) e.1.slot) with
  | none =>
      simp [matched] at occ
      simp [matched, occ, dropEvents]
  | some index =>
      obtain ⟨t, at_, slot, pos⟩ := coldWildcardIndexAt_some matched
      have owned : e.1.occ = some t.occ := by simpa [matched, at_] using occ
      simp [matched, removedEvents, at_, ColdWildcardOccurrenceSyncReceipt.events, dropEvents, owned,
        slot, pos, report]

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The exact chronological drain witnesses name the same wildcard events as
the receipt list indexed into the original tracked input. -/
theorem ColdWildcardResolvingSynced.occurrence_removal_events
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {pre post : List ColdWildcardManyDrop}
    {esPre esPost : List RetainedUdpEvent} {oldAddrs : UdpEffect.AddressLists}
    {addrs' : Addr} {uPre uSized uDrained : Udp UM U P Rows Addr}
    (synced : ColdWildcardResolvingSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    (report : ColdWildcardResolvingReports udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now s.stack.sizes
      { ss.udp.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
      uPre uSized uDrained ss'.udp.udp (udpSyncLive s.stack)
      (coldWildcardOwed ss.udp.udp history.base.refusal) pre post history.base.tracked history.lookups)
    {removals : List ColdWildcardOccurrenceSyncReceipt}
    (ordered : removals.map (·.removal) = coldWildcardSyncRemoved history.base.tracked pre post)
    (corresponds : ∀ r ∈ removals, history.base.tracked[r.removal.index]? = some r.tracked ∧
      r.answer = r.removal.drain.answer r.tracked.occ.slot) :
    removals.flatMap (·.events (udpSyncLive s.stack)) =
      coldWildcardFailedEvents pre ++ coldWildcardDropEvents (udpSyncLive s.stack) pre post := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, first, _, _, _, _⟩ := synced.stages
  have firstEvents := removedEvents_drain (live := udpSyncLive s.stack) (drain := .first)
    (earlier := []) (tracked := history.base.tracked) (drops := pre) fun _ _ here => by
      obtain ⟨_, zero, owner, answer⟩ := first.owner_at here
      exact ⟨by rw [List.nil_append, zero]; exact owner, answer⟩
  have secondEvents := removedEvents_drain (live := udpSyncLive s.stack) (drain := .second)
    (earlier := pre) (tracked := history.base.tracked) (drops := post) fun k d here => by
      obtain ⟨_, _, _, _, _, _, chain, _⟩ := report.sized k d here
      exact ⟨(chain.owner_at here).1, synced.postUnfit d (List.mem_of_getElem? here)⟩
  rw [← dropEvents_first (udpSyncLive s.stack) pre, ← dropEvents_second, ← firstEvents, ← secondEvents,
    ← List.flatMap_append]
  change _ = (coldWildcardSyncRemoved history.base.tracked pre post).flatMap _
  rw [← ordered, List.flatMap_map]
  apply List.flatMap_congr
  intro r picked
  obtain ⟨at_, answer⟩ := corresponds r picked
  cases r with
  | mk removal t id report =>
      change report = removal.drain.answer t.occ.slot at answer
      simp [removedEvents, at_, ColdWildcardOccurrenceSyncReceipt.events, answer]

#print axioms ColdWildcardResolvingSynced.occurrence_removal_events

end StackGlue.Poll
