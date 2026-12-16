import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportsPull
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportsIndex
import StackProofs.Top.Glue.PollUdpColdWildcardManySync

/-! # Each queued wildcard over one native slow sync, and its report -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardSyncReports

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- What one slow sync did with each queued wildcard, by its index in `tracked`.
The first drain runs from `u` to `uPre` at the limits `a`, the second from
`uSized` to `uDrained` at the limits `b`. `pre` and `post` are the entries
native code dropped, and `owed` the report owed on entry. -/
structure ColdWildcardSyncReported (mem : memory.Memory UM U P Rows Addr) (now : U64)
    (a b : Usize × Usize) (u uPre uSized uDrained : UdpState) (live : UdpLiveCfg)
    (owed : List (Ab × Option ColdWildcardOccurrence)) (pre post : List ColdWildcardManyDrop)
    (tracked : List ColdWildcardTracked) : Prop where
  /-- The report owed on entry is the answer of the first pull, before any new one. -/
  owedFirst : ∀ r ∈ owed, owed = [r] ∧
    UdpReportPulled mem now u uPre ((owed ++ coldWildcardDropReports pre).map Prod.fst) 0 r.1
  /-- The wildcard removed at index `r.index` was queued at `t`. When its turn
  came it was first on its row, native code dropped that entry because it did not
  fit, and pull number `rank` of that drain, after the report owed on entry,
  answered `DoesNotFit`. -/
  removed : ∀ r ∈ coldWildcardSyncRemoved tracked pre post, ∃ t d rows before rows' after,
    tracked[r.index]? = some t ∧ (r.drain.pick pre post)[r.rank]? = some d ∧
    t.occ.slot = d.slot ∧ d.occ = some t.occ ∧
    t.pos = coldWildcardGone (r.drain.pick [] pre ++ (r.drain.pick pre post).take r.rank) d.slot ∧
    ColdWildcardDrops mem (r.drain.pick a b).1 (r.drain.pick a b).2 (r.drain.pick u uPre).rows
      (r.drain.pick tracked (coldWildcardAfterDrops (coldWildcardGone pre) tracked))
      ((r.drain.pick pre post).take r.rank) rows before ∧
    ({ t with pos := 0 } : ColdWildcardTracked) ∈ before ∧
    ColdWildcardDropAt mem (r.drain.pick a b).1 (r.drain.pick a b).2 rows before d rows' after ∧
    fits_family d.entry.remote d.entry.len (r.drain.pick a b).1 (r.drain.pick a b).2 = ok false ∧
    UdpReportPulled mem now (r.drain.pick u uSized) (r.drain.pick uPre uDrained)
      ((r.drain.pick (owed ++ coldWildcardDropReports pre) (coldWildcardDropReports post)).map Prod.fst)
      (r.drain.pick owed.length 0 + r.rank) (.Sent (.Refused .DoesNotFit))
  /-- A report for a wildcard is the one owed on entry or the report of exactly one
  removed index. -/
  reported : ∀ drain k report occ,
    (drain.pick (owed ++ coldWildcardDropReports pre) (coldWildcardDropReports post))[k]? =
      some (report, some occ) →
    (drain = .first ∧ k < owed.length) ∨
    ∃! r, r ∈ coldWildcardSyncRemoved tracked pre post ∧ r.drain = drain ∧
      drain.pick owed.length 0 + r.rank = k
  /-- The list is in native order: the first drain, then the second, and within a
  drain by pull. -/
  ordered : (coldWildcardSyncRemoved tracked pre post).Pairwise fun r later =>
    (r.drain = .first ∧ later.drain = .second) ∨ (r.drain = later.drain ∧ r.rank < later.rank)
  /-- No index is removed twice. -/
  once : ((coldWildcardSyncRemoved tracked pre post).map (·.index)).Nodup
  /-- A queued index was removed exactly when fewer entries were ahead of it than
  left its row. Any other index is still queued. -/
  split : ∀ j t, tracked[j]? = some t →
    (j ∈ (coldWildcardSyncRemoved tracked pre post).map (·.index) ↔
      t.pos < coldWildcardGone (pre ++ post) t.occ.slot)
  /-- The wildcards queued after the sync are those at the other indices, in the
  same order, each moved down by the entries gone from its row. -/
  left : coldWildcardSynced live (pre ++ post) tracked =
    coldWildcardSyncLeft live (pre ++ post)
      ((coldWildcardSyncRemoved tracked pre post).map (·.index)) tracked

/-- The drop with number `k` of a list, with the rows and trackers it met. -/
theorem ColdWildcardDrops.at_rank {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked')
    {k : Nat} {d : ColdWildcardManyDrop} (here : drops[k]? = some d) :
    ∃ rows₁ before rows₂ after, ColdWildcardDrops mem z4 z6 rows tracked (drops.take k) rows₁ before ∧
      ColdWildcardDropAt mem z4 z6 rows₁ before d rows₂ after := by
  induction gone generalizing k with
  | nil => simp at here
  | cons one _ ih =>
    cases k with
    | zero =>
      obtain rfl := Option.some.inj here
      exact ⟨_, _, _, _, .nil _ _, one⟩
    | succ k =>
      obtain ⟨_, _, _, _, earlier, at_⟩ := ih (by simpa using here)
      exact ⟨_, _, _, _, .cons one earlier, at_⟩

/-- The drop that took the index `j` found that wildcard first on its row. The
drops follow `earlier`, which left `coldWildcardAfterDrops` of `tracked`. -/
theorem ColdWildcardDrops.removed_at {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {earlier drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows
      (coldWildcardAfterDrops (coldWildcardGone earlier) tracked) drops rows' tracked')
    {k j : Nat} {d : ColdWildcardManyDrop} (here : drops[k]? = some d)
    (found : coldWildcardIndexAt tracked d.slot (coldWildcardGone (earlier ++ drops.take k) d.slot) =
      some j) :
    d.report = .Sent (.Refused .DoesNotFit) ∧ ∃ t rows₁ before rows₂ after,
      tracked[j]? = some t ∧ t.occ.slot = d.slot ∧ d.occ = some t.occ ∧
      t.pos = coldWildcardGone (earlier ++ drops.take k) d.slot ∧
      ColdWildcardDrops mem z4 z6 rows (coldWildcardAfterDrops (coldWildcardGone earlier) tracked)
        (drops.take k) rows₁ before ∧
      ({ t with pos := 0 } : ColdWildcardTracked) ∈ before ∧
      ColdWildcardDropAt mem z4 z6 rows₁ before d rows₂ after ∧
      fits_family d.entry.remote d.entry.len z4 z6 = ok false := by
  obtain ⟨t, at_, slot, pos⟩ := coldWildcardIndexAt_some found
  obtain ⟨rows₁, before, rows₂, after, taken, one⟩ := gone.at_rank here
  have met : before = coldWildcardAfterDrops (coldWildcardGone (earlier ++ drops.take k)) tracked := by
    rw [taken.tracked_eq, coldWildcardAfterDrops_add]
    exact congrArg (coldWildcardAfterDrops · tracked)
      (funext fun i => (coldWildcardGone_append earlier (drops.take k) i).symm)
  have occ : d.occ = some t.occ := by
    rw [one.occ, met, coldWildcardOccAt_afterDrops, Nat.add_zero, coldWildcardOccAt_eq_index, found]
    simp [at_]
  obtain ⟨unfit, report⟩ := (ColdWildcardDrops.cons one (.nil _ _)).wildcard_unfit
    (List.mem_singleton.mpr rfl) (by rw [occ]; simp)
  refine ⟨report, t, rows₁, before, rows₂, after, at_, slot, occ, pos, taken, ?_, one, unfit⟩
  rw [met, mem_coldWildcardAfterDrops]
  simpa only [Nat.zero_add, slot, ← pos] using List.mem_of_getElem? at_

/-- A dropped wildcard has an index. -/
theorem ColdWildcardDrops.index_of_wild {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {earlier drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows
      (coldWildcardAfterDrops (coldWildcardGone earlier) tracked) drops rows' tracked')
    {k : Nat} {d : ColdWildcardManyDrop} (here : drops[k]? = some d) (wild : d.occ ≠ none) :
    ∃ j, coldWildcardIndexAt tracked d.slot (coldWildcardGone (earlier ++ drops.take k) d.slot) =
      some j := by
  obtain ⟨_, before, _, _, taken, one⟩ := gone.at_rank here
  rw [one.occ, taken.tracked_eq, coldWildcardAfterDrops_add, coldWildcardOccAt_afterDrops,
    Nat.add_zero, coldWildcardOccAt_eq_index] at wild
  rw [coldWildcardGone_append]
  exact Option.ne_none_iff_exists'.mp fun none_ => wild (by
    simp only [coldWildcardGone] at none_ ⊢
    rw [none_]; rfl)

/-- The report of drop number `k`, behind the ones owed before. -/
theorem coldWildcard_report_at {owed : List (Ab × Option ColdWildcardOccurrence)}
    {drops : List ColdWildcardManyDrop} {k : Nat} {d : ColdWildcardManyDrop}
    (here : drops[k]? = some d) :
    ((owed ++ coldWildcardDropReports drops).map Prod.fst)[owed.length + k]? = some d.report := by
  rw [List.getElem?_map, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
    coldWildcardDropReports, List.getElem?_map, here]
  rfl

/-- Both drains, from the drops and the reports of each. -/
theorem coldWildcardSyncReported_of_drains {mem : memory.Memory UM U P Rows Addr} {now : U64}
    {a b : Usize × Usize} {u uPre uSized uDrained : UdpState} (live : UdpLiveCfg)
    {owed : List (Ab × Option ColdWildcardOccurrence)} {pre post : List ColdWildcardManyDrop}
    {tracked tracked₁ tracked₂ : List ColdWildcardTracked}
    (inOrder : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    (single : owed.length ≤ 1)
    (first : ColdWildcardDrops mem a.1 a.2 u.rows tracked pre uPre.rows tracked₁)
    (second : ColdWildcardDrops mem b.1 b.2 uPre.rows tracked₁ post uDrained.rows tracked₂)
    (preDrain : UdpSendErrorDrainReports mem now u uPre ((owed ++ coldWildcardDropReports pre).map Prod.fst))
    (postDrain : UdpSendErrorDrainReports mem now uSized uDrained ((coldWildcardDropReports post).map Prod.fst)) :
    ColdWildcardSyncReported mem now a b u uPre uSized uDrained live owed pre post tracked := by
  obtain rfl : tracked₁ = coldWildcardAfterDrops (coldWildcardGone pre) tracked := first.tracked_eq
  have first₀ : ColdWildcardDrops mem a.1 a.2 u.rows
      (coldWildcardAfterDrops (coldWildcardGone []) tracked) pre uPre.rows
      (coldWildcardAfterDrops (coldWildcardGone pre) tracked) := by
    rw [show coldWildcardGone [] = fun _ => 0 from rfl, coldWildcardAfterDrops_zero]; exact first
  have split := fun j t (here : tracked[j]? = some t) =>
    coldWildcardSyncRemoved_iff inOrder pre post here
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun drain k report occ here => ?_,
    coldWildcardSyncRemoved_ordered .., coldWildcardSyncRemoved_once .., split,
    coldWildcardSynced_eq_left split⟩
  · obtain ⟨one, rfl⟩ : ∃ x, owed = [x] := by
      cases owed with
      | nil => cases hr
      | cons x rest => cases rest with
        | nil => exact ⟨x, rfl⟩
        | cons _ _ => simp at single
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨rfl, preDrain.pulled rfl⟩
  · obtain ⟨index, drain, rank⟩ := r
    obtain ⟨d, here, found⟩ := mem_coldWildcardSyncRemoved.mp hr
    cases drain with
    | first =>
      obtain ⟨report, t, rows₁, before, rows₂, after, at_, slot, occ, pos, taken, head, one, unfit⟩ :=
        first₀.removed_at here found
      rw [show coldWildcardGone [] = fun _ => 0 from rfl, coldWildcardAfterDrops_zero] at taken
      exact ⟨t, d, rows₁, before, rows₂, after, at_, here, slot, occ, pos, taken, head, one, unfit,
        preDrain.pulled (report ▸ coldWildcard_report_at here)⟩
    | second =>
      obtain ⟨report, t, rows₁, before, rows₂, after, at_, slot, occ, pos, taken, head, one, unfit⟩ :=
        second.removed_at here found
      exact ⟨t, d, rows₁, before, rows₂, after, at_, here, slot, occ, pos, taken, head, one, unfit,
        postDrain.pulled (report ▸ coldWildcard_report_at (owed := []) here)⟩
  · have whole : ∀ rank d, (drain.pick pre post)[rank]? = some d → d.occ ≠ none →
        drain.pick owed.length 0 + rank = k →
        ∃! r, r ∈ coldWildcardSyncRemoved tracked pre post ∧ r.drain = drain ∧
          drain.pick owed.length 0 + r.rank = k := by
      intro rank d at_ wild number
      have : ∃ j, coldWildcardIndexAt tracked d.slot (coldWildcardGone
          (drain.pick [] pre ++ (drain.pick pre post).take rank) d.slot) = some j := by
        cases drain with
        | first => exact first₀.index_of_wild at_ wild
        | second => exact second.index_of_wild at_ wild
      obtain ⟨j, found⟩ := this
      refine ⟨⟨j, drain, rank⟩, ⟨mem_coldWildcardSyncRemoved.mpr ⟨d, at_, found⟩, rfl, number⟩, ?_⟩
      rintro ⟨j', drain', rank'⟩ ⟨mem_, sameDrain, number'⟩
      obtain rfl : drain' = drain := sameDrain
      obtain rfl : rank' = rank := by simp only at number'; omega
      obtain ⟨d', at', found'⟩ := mem_coldWildcardSyncRemoved.mp mem_
      obtain rfl := Option.some.inj (at_.symm.trans at')
      obtain rfl := Option.some.inj (found.symm.trans found')
      rfl
    cases drain with
    | first =>
      by_cases early : k < owed.length
      · exact .inl ⟨rfl, early⟩
      · refine .inr ?_
        simp only [ColdWildcardSyncDrain.pick] at here
        rw [List.getElem?_append_right (Nat.le_of_not_lt early), coldWildcardDropReports,
          List.getElem?_map] at here
        obtain ⟨d, at_, eq⟩ := Option.map_eq_some_iff.mp here
        exact whole (k - owed.length) d at_ (by rw [(Prod.mk.inj eq).2]; simp)
          (by simp only [ColdWildcardSyncDrain.pick]; omega)
    | second =>
      refine .inr ?_
      simp only [ColdWildcardSyncDrain.pick] at here
      rw [coldWildcardDropReports, List.getElem?_map] at here
      obtain ⟨d, at_, eq⟩ := Option.map_eq_some_iff.mp here
      exact whole k d at_ (by rw [(Prod.mk.inj eq).2]; simp) (by simp [ColdWildcardSyncDrain.pick])

/-- The wildcards of one native slow sync, from its own receipt. `inOrder` is a
field of every state these lists come from. -/
theorem ColdWildcardManySynced.occurrence_reports
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {pre post : List ColdWildcardManyDrop}
    {esPre esPost : List RetainedUdpEvent} {oldAddrs : UdpEffect.AddressLists}
    (synced : ColdWildcardManySynced tcp udp s ss ss' c₀ facts₀ n l h tracked refusal wcLog
      pre post esPre esPost oldAddrs)
    (inOrder : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos) :
    ∃ addrs' uPre uSized uDrained uChecked tMtu,
      RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
        ((coldWildcardOwed ss.udp.udp refusal ++ coldWildcardDropReports pre).map Prod.fst)
        ((coldWildcardDropReports post).map Prod.fst) ∧
      ColdWildcardSyncReported udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now
        (ss.udp.udp.size4_max, ss.udp.udp.size6_max) s.stack.sizes
        { ss.udp.udp with
          source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
        uPre uSized uDrained (udpSyncLive s.stack) (coldWildcardOwed ss.udp.udp refusal)
        pre post tracked := by
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, _, _, receipt, first, second⟩ := synced.stages
  exact ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, receipt,
    coldWildcardSyncReported_of_drains _ inOrder (by rw [coldWildcardOwed_length]; split <;> simp)
      first second receipt.preDrain receipt.postDrain⟩

end ColdWildcardSyncReports

#print axioms coldWildcardSyncReported_of_drains
#print axioms ColdWildcardManySynced.occurrence_reports

end StackGlue.Poll
