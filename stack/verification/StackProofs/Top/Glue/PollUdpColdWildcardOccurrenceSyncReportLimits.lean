import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportLimitsList
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportsOrder

/-! # The size limit behind each wildcard refused by a slow sync

Each queued wildcard a slow sync removed is tied to its place in the native
queue, to the native size check that dropped it, and to the limit that check put
in the report slot. The public report stays `DoesNotFit`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardSyncReportLimits

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The size refusals of one slow sync. The first drain runs from `u` at the
limits `a`, before the new ones are written. `set_sizes` writes `b` over `uPre`
and gives `uSized`, where the second drain starts. -/
structure ColdWildcardSyncReportLimits (mem : memory.Memory UM U P Rows Addr) (now : U64)
    (a b : Usize × Usize) (u uPre uSized : UdpState)
    (owed : List (Ab × Option ColdWildcardOccurrence)) (pre post : List ColdWildcardManyDrop)
    (tracked : List ColdWildcardTracked) : Prop where
  /-- The wildcard removed at index `r.index` was `t`. On entry to the sync the
  entry native code later dropped was at place `t.pos` of its row's queue and
  held the wildcard's octets. -/
  refused : ∀ r ∈ coldWildcardSyncRemoved tracked pre post, ∃ t d sock es met pay check,
    tracked[r.index]? = some t ∧ (r.drain.pick pre post)[r.rank]? = some d ∧
    d.slot = t.occ.slot ∧ d.occ = some t.occ ∧ d.report = .Sent (.Refused .DoesNotFit) ∧
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows t.occ.slot = ok (some sock) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay ∧
    es[t.pos]? = some d.entry ∧ (check = .Unchecked ∨ check = .Held) ∧
    ColdWildcardEntryMatch t.occ check pay.val d.entry ∧
    ColdWildcardSizeRefused mem now (r.drain.pick a b) (r.drain.pick none (some uPre))
      (r.drain.pick u uSized) (r.drain.pick u uPre).rows
      (r.drain.pick tracked (coldWildcardAfterDrops (coldWildcardGone pre) tracked))
      (r.drain.pick pre post) r.rank (r.drain.pick owed.length 0 + r.rank) d t.occ
  /-- All reports of both drains that are for a wildcard, in native order: the one
  owed on entry, if any, then one for each removed index. There are no others. -/
  reports : coldWildcardOwnReports (owed ++ coldWildcardDropReports pre ++ coldWildcardDropReports post) =
    coldWildcardOwnReports owed ++
      coldWildcardSizeReports tracked (coldWildcardSyncRemoved tracked pre post)
  /-- The report slot holds a size refusal on entry, or no wildcard goes before
  the new limits are written. -/
  beforeWrite : u.send_error_at ≠ UNFIT → ∀ r ∈ coldWildcardSyncRemoved tracked pre post, r.drain = .second

/-- The limits behind the native drops that `ColdWildcardManySynced.native_order`
gives. `pre₀` are the first drain's drops in any receipt of the same run. -/
theorem coldWildcardSyncReportLimits_of_pulled {mem : memory.Memory UM U P Rows Addr} {now : U64}
    {a b : Usize × Usize} {u uPre uSized uDrained : UdpState} {live : UdpLiveCfg}
    {owed : List (Ab × Option ColdWildcardOccurrence)} {pre₀ pre post : List ColdWildcardManyDrop}
    {tracked tracked₁ : List ColdWildcardTracked}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sizes : (u.size4_max, u.size6_max) = a)
    (slot : owed.length = if u.send_error = none then 0 else 1)
    (gone : ColdWildcardDrops mem a.1 a.2 u.rows tracked pre₀ uPre.rows tracked₁)
    (byRow : ∀ i, coldWildcardDropsAt pre i = coldWildcardDropsAt pre₀ i)
    (free : uPre.send_error = none) (wrote : Udp.set_sizes mem uPre b.1 b.2 = ok uSized)
    (reported : ColdWildcardSyncReported mem now a b u uPre uSized uDrained live owed pre post tracked)
    (first : ColdWildcardDropsPulled mem now a u.rows tracked u owed.length pre)
    (second : ColdWildcardDropsPulled mem now b uPre.rows
      (coldWildcardAfterDrops (coldWildcardGone pre) tracked) uSized 0 post) :
    ColdWildcardSyncReportLimits mem now a b u uPre uSized owed pre post tracked := by
  have slotFree : pre ≠ [] → owed.length = 1 := fun some_ => by
    by_cases none_ : u.send_error = none
    · obtain ⟨answers, at_, _, _, pulls, number, _, filled, _⟩ :=
        first 0 (pre.head some_) (by rw [← List.head?_eq_getElem?, List.head?_eq_some_head some_])
      rw [slot, ite_eq_left none_] at number
      obtain rfl := List.length_eq_zero_iff.mp number
      cases pulls
      exact (filled none_).elim
    · rw [slot, ite_eq_right none_]
  have zeroGone : coldWildcardAfterDrops (coldWildcardGone []) tracked = tracked :=
    coldWildcardAfterDrops_zero tracked
  have ownerPre : ∀ k d, pre[k]? = some d →
      d.occ = coldWildcardOccAt tracked d.slot (coldWildcardGone ([] ++ pre.take k) d.slot) ∧
        (d.occ ≠ none → d.report = .Sent (.Refused .DoesNotFit)) := fun k d here => by
    obtain ⟨_, _, _, _, _, _, chain, _⟩ := first k d here
    exact ColdWildcardDrops.owner_at (zeroGone.symm ▸ chain) here
  have ownerPost : ∀ k d, post[k]? = some d →
      d.occ = coldWildcardOccAt tracked d.slot (coldWildcardGone (pre ++ post.take k) d.slot) ∧
        (d.occ ≠ none → d.report = .Sent (.Refused .DoesNotFit)) := fun k d here => by
    obtain ⟨_, _, _, _, _, _, chain, _⟩ := second k d here
    exact ColdWildcardDrops.owner_at chain here
  refine ⟨fun r hr => ?_, ?_, fun notUnfit r hr => ?_⟩
  · obtain ⟨t, d, _, _, _, _, at_, here, slotEq, wild, pos, _⟩ := reported.removed r hr
    obtain ⟨index, drain, rank⟩ := r
    cases drain with
    | first =>
      simp only [ColdWildcardSyncDrain.pick, List.nil_append] at here pos ⊢
      have report := (ownerPre _ _ here).2 (by rw [wild]; simp)
      obtain ⟨_, _, _, _, _, _, chain, _⟩ := first rank d here
      have last : (pre.take (rank + 1))[rank]? = some d := by rw [List.getElem?_take_of_lt (by omega), here]
      obtain ⟨sock, es, met, pay, read, view⟩ := chain.start_row (List.mem_of_getElem? last)
      obtain ⟨entry, owner, _⟩ := chain.entry_before last read view
      rw [List.take_take, Nat.min_eq_left (by omega), ← pos] at entry
      obtain ⟨check, source, match_⟩ := owner _ wild
      exact ⟨t, d, sock, es, met, pay, check, at_, here, slotEq.symm, wild, report, by rw [slotEq]; exact read,
        view, entry, source, match_, first.size_refused rows sizes
          (.inl ⟨slotFree (List.ne_nil_of_mem (List.mem_of_getElem? here)), rfl⟩) here report wild⟩
    | second =>
      simp only [ColdWildcardSyncDrain.pick] at here pos ⊢
      have report := (ownerPost _ _ here).2 (by rw [wild]; simp)
      obtain ⟨_, _, _, _, _, _, chain, _⟩ := second rank d here
      have last : (post.take (rank + 1))[rank]? = some d := by rw [List.getElem?_take_of_lt (by omega), here]
      obtain ⟨sock₁, es₁, met₁, pay₁, read₁, view₁⟩ := chain.start_row (List.mem_of_getElem? last)
      obtain ⟨entry, owner, _⟩ := chain.entry_before last read₁ view₁
      rw [List.take_take, Nat.min_eq_left (by omega)] at entry
      obtain ⟨check, source, match_⟩ := owner _ wild
      obtain ⟨sock, es, met, pay, read, view⟩ := gone.start_of_end read₁ view₁
      obtain ⟨sock₂, es₂, read₂, split, view₂, _⟩ := gone.row read view
      obtain rfl := Option.some.inj (Library.ok_inj (read₁.symm.trans read₂))
      obtain ⟨rfl, rfl, rfl⟩ := coldWildcard_view_unique view₁ view₂
      have place : es[t.pos]? = some d.entry := by
        rw [pos, coldWildcardGone_append, split, ← byRow, coldWildcardGone,
          ← List.length_map (f := ColdWildcardManyDrop.entry), List.getElem?_append_right (Nat.le_add_right ..),
          Nat.add_sub_cancel_left]
        exact entry
      have written := second.size_refused (old := some uPre) rows
        (by have := udp_set_sizes_sizes rows wrote; rw [this.1, this.2])
        (.inr ⟨rfl, uPre, rfl, free, wrote, rfl⟩) here report wild
      exact ⟨t, d, sock, es, _, _, check, at_, here, slotEq.symm, wild, report, by rw [slotEq]; exact read,
        view, place, source, match_, written⟩
  · have one := coldWildcardOwnReports_drops (drain := .first) ownerPre
    have two := coldWildcardOwnReports_drops (drain := .second) ownerPost
    simp only [coldWildcardOwnReports, coldWildcardSizeReports, coldWildcardSyncRemoved,
      List.filterMap_append, List.append_assoc] at one two ⊢
    rw [one, two]
  · obtain ⟨index, drain, rank⟩ := r
    cases drain with
    | second => rfl
    | first =>
      obtain ⟨_, d, _, _, _, _, _, here, _, wild, _⟩ := reported.removed _ hr
      simp only [ColdWildcardSyncDrain.pick] at here
      obtain ⟨_, at_, _, _, pulls, _, _, filled, answer⟩ := first rank d here
      rw [(ownerPre _ _ here).2 (by rw [wild]; simp)] at answer
      have other := ((pulls.keeps rows).2 (.inr notUnfit)).resolve_left filled
      obtain ⟨⟨_, eq⟩, _⟩ := udp_pull_other filled other answer
      cases eq

/-- The actual slow sync. The drops `pre'` and `post'` are in native order. Under
the relation no size refusal is owed on entry, so each removed wildcard went at
the new limits `s.stack.sizes`. -/
theorem ColdWildcardManySynced.report_limits
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {pre post : List ColdWildcardManyDrop}
    {esPre esPost : List RetainedUdpEvent} {oldAddrs : UdpEffect.AddressLists}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (phases : ss.udp.udp.send_error = none →
      ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      ss.udp.udp l h q tagged tracked refusal)
    (synced : ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h tracked refusal wcLog
      pre post esPre esPost oldAddrs) :
    ∃ addrs' uPre uSized uDrained uChecked tMtu pre' post',
      let start := { ss.udp.udp with
        source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
      let old := (ss.udp.udp.size4_max, ss.udp.udp.size6_max)
      RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
        ((coldWildcardOwed ss.udp.udp refusal ++ coldWildcardDropReports pre').map Prod.fst)
        ((coldWildcardDropReports post').map Prod.fst) ∧
      ColdWildcardSyncReported udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now old
        s.stack.sizes start uPre uSized uDrained (udpSyncLive s.stack)
        (coldWildcardOwed ss.udp.udp refusal) pre' post' tracked ∧
      ColdWildcardSyncReportLimits udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now old
        s.stack.sizes start uPre uSized (coldWildcardOwed ss.udp.udp refusal) pre' post' tracked ∧
      (∀ r ∈ coldWildcardSyncRemoved tracked pre' post', r.drain = .second) ∧
      (∀ occ, ((.Sent (.Refused .DoesNotFit) : Ab), some occ) ∉ coldWildcardOwed ss.udp.udp refusal) ∧
      (∀ i, coldWildcardDropsAt pre' i = coldWildcardDropsAt pre i ∧
        coldWildcardDropsAt post' i = coldWildcardDropsAt post i) ∧
      coldWildcardSynced (udpSyncLive s.stack) (pre' ++ post') tracked =
        coldWildcardSynced (udpSyncLive s.stack) (pre ++ post) tracked := by
  obtain ⟨addrs₀, uPre₀, _, _, _, _, _, _, receipt₀, gone, _⟩ := synced.stages
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, pre', post', receipt, reported, first, second,
    byRow, left⟩ := synced.native_order storage hSendFacts sources phases st
  obtain rfl := Library.ok_inj (receipt₀.steps.setAddresses.symm.trans receipt.steps.setAddresses)
  obtain rfl := receipt₀.steps.preDrain.unique receipt.steps.preDrain
  have notUnfit := st.notUnfit
  have limits := coldWildcardSyncReportLimits_of_pulled
    (u := { ss.udp.udp with
      source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs₀ })
    (udpRowsOkOfLawful storage.rows) rfl
    (coldWildcardOwed_length ss.udp.udp refusal) gone (fun i => (byRow i).1) receipt.steps.preDrainEmpty
    receipt.steps.setSizes reported first second
  have noSize : ∀ occ, ((.Sent (.Refused .DoesNotFit) : Ab), some occ) ∉
      coldWildcardOwed ss.udp.udp refusal := fun occ mem_ => by
    unfold coldWildcardOwed at mem_
    cases owed : ss.udp.udp.send_error with
    | none => rw [owed] at mem_; cases mem_
    | some why =>
      rw [owed] at mem_
      dsimp only at mem_
      rw [ite_eq_right (notUnfit.resolve_left (by rw [owed]; simp))] at mem_
      cases (Prod.mk.inj (List.mem_singleton.mp mem_)).1
  refine ⟨addrs₀, uPre₀, uSized, uDrained, uChecked, tMtu, pre', post', receipt, reported, limits, ?_,
    noSize, byRow, left⟩
  rcases notUnfit with free | other
  · intro r hr
    obtain ⟨index, drain, rank⟩ := r
    cases drain with
    | second => rfl
    | first =>
      obtain ⟨_, d, _, _, _, _, _, here, _⟩ := reported.removed _ hr
      simp only [ColdWildcardSyncDrain.pick] at here
      obtain ⟨_, at_, _, _, pulls, _, _, filled, _⟩ := first rank d here
      cases pulls with
      | nil => exact (filled free).elim
      | cons owed _ _ => exact (owed free).elim
  · exact limits.beforeWrite other

end ColdWildcardSyncReportLimits

#print axioms coldWildcardSyncReportLimits_of_pulled
#print axioms ColdWildcardManySynced.report_limits

end StackGlue.Poll
