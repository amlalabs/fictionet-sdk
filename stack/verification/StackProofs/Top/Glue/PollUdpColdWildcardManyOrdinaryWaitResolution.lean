import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSend
import StackProofs.Top.Glue.PollUdpColdWildcardManyOrdinaryWaitResolutionDrain
import StackProofs.Top.Glue.PollUdpColdWildcardManyOrdinaryWaitResolutionUnblocked

/-! # A failed IPv6 lookup refuses every ordinary packet that waits for it

`coldWildcardMany_socket_failed_v6_refuses` reads one actual
`socketUpper.failed_v6`: the reports in order, the packets that left, and the
history at the returned sockets. A packet that waits for another lookup keeps
waiting, and a wildcard behind a refused packet moves up one index. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr TM UE TE B G C O : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The notice that `token` failed, the refusal owed before it, then the refusals
of the rows in `failed`. -/
def coldWildcardFailedLookupEvents (token : U64) (slot : Usize)
    (owed : Option fictionet_interface_datagrams.SendRefusal)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (failed : List Usize) : ColdWildcardEgressEvents :=
  (ColdWildcardEgressEvents.append ⟨[retainedFailedV6 token], [.failed token.val], []⟩
    (coldWildcardOwedReportEvents slot owed refusal)).append (udpFailedRowsEvents failed)

/-- The history after it. -/
abbrev ColdWildcardEgressHistory.afterFailedLookup (history : ColdWildcardEgressHistory) (token : U64)
    (slot : Usize) (owed : Option fictionet_interface_datagrams.SendRefusal) (failed : List Usize) :
    ColdWildcardEgressHistory :=
  history.next (coldWildcardFailedLookupEvents token slot owed history.refusal failed)
    (history.tracked.map fun t => t.settled.behindHeads failed) none

/-- What `socketUpper.failed_v6` for `token` did from `before` to `after`.
`failed` are the rows whose first packet was refused, and `tagged` the ordinary
packets queued before. -/
structure ColdWildcardLookupRefused (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (now token : U64)
    (history : ColdWildcardEgressHistory) (q q' : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) (before after : Socks) (failed : List Usize) : Prop where
  rows : UdpRowsWhere udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp.rows n (udpLookupLost token) failed
  /-- The refusal owed before comes first, then one report for each failed row. -/
  reports : ∃ marked,
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp now token = ok marked ∧
    UdpSendErrorDrainReports udp.fictionet_layer_udpmemoryMemoryInst now marked after.udp.udp
      (before.udp.udp.send_error.toList.map (udpRefusalReport before.udp.udp.send_error_at) ++
        failed.map fun i => udpRefusalReport i .AddressUnreachable6)
  native : UdpFailedHeadsGone udp.fictionet_layer_udpmemoryMemoryInst token before.udp.udp after.udp.udp failed
  /-- Each refused packet was ordinary, first on its row, and waited for `token`,
  or for a lookup that had failed while another report was owed. -/
  refused : ∀ i ∈ failed, coldWildcardAt history.tracked i 0 = false ∧ ∃ packet,
    pendingAtRow i tagged = packet :: pendingAtRow i (udpHeadsRemoved failed tagged) ∧
    (packet.resolution = .waiting token.val ∨ ∃ old, packet.resolution = .failed old)
  others : ∀ i, i ∉ failed → pendingAtRow i (udpHeadsRemoved failed tagged) = pendingAtRow i tagged
  /-- A packet that waits for another lookup still waits for it. -/
  stillWaits : ∀ i hop packet, hop ≠ token →
    ColdWildcardOrdinaryWaiting udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp tagged
      history.tracked i hop packet →
    ColdWildcardOrdinaryWaiting udp.fictionet_layer_udpmemoryMemoryInst after.udp.udp
      (udpHeadsRemoved failed tagged) (history.tracked.map fun t => t.settled.behindHeads failed) i hop packet
  live : q'.live = q.live
  state : ColdWildcardManyTableState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n after.udp.udp
    (history.afterFailedLookup token before.udp.udp.send_error_at before.udp.udp.send_error failed).events.ordinary
    (history.afterFailedLookup token before.udp.udp.send_error_at before.udp.udp.send_error failed).events.pulls
    q' (udpHeadsRemoved failed tagged) (history.tracked.map fun t => t.settled.behindHeads failed) none
    (history.afterFailedLookup token before.udp.udp.send_error_at before.udp.udp.send_error failed).events.wildcards
  at_ : (history.afterFailedLookup token before.udp.udp.send_error_at before.udp.udp.send_error failed).At
    udp c₀ facts₀ n after

/-- Once no packet's lookup has failed, the notice changed no queued packet. -/
private theorem failed_notice_changes_none {token : U64} {left : List (Usize × Udp.Host.PendingSend)}
    (clean : ∀ e ∈ left.map (pendingAfterFailedV6 token), e.2.resolution.isFailed = false) :
    left.map (pendingAfterFailedV6 token) = left := by
  refine (List.map_congr_left fun e he => ?_).trans (List.map_id left)
  have good := clean _ (List.mem_map_of_mem he)
  obtain ⟨i, packet⟩ := e
  unfold pendingAfterFailedV6 at good ⊢
  have keeps : packet.resolution.recordFailure token.val = packet.resolution := by
    dsimp only at good
    cases r : packet.resolution with
    | ready | failed _ => rfl
    | waiting hop =>
      rw [r] at good
      unfold Udp.Host.SendResolution.recordFailure at good ⊢
      dsimp only at good ⊢
      split
      · rename_i eq; rw [ite_eq_left eq] at good; cases good
      · rfl
  simp only [keeps, id]

private theorem behindHeads_at (failed : List Usize) (tracked : List ColdWildcardTracked) {i : Usize}
    (kept : i ∉ failed) (k : Nat) :
    coldWildcardAt (tracked.map fun t => t.settled.behindHeads failed) i k = coldWildcardAt tracked i k := by
  unfold coldWildcardAt
  rw [List.any_map]
  congr 1; funext t
  unfold ColdWildcardTracked.behindHeads
  by_cases here : t.occ.slot = i
  · simp [here, kept, (ColdWildcardTracked.settled_same t).2]
  · simp only [Function.comp_apply]
    split <;> simp [here]

/-- What the socket call did to the UDP table, with the state after it. -/
private theorem failed_lookup_state {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s marked out : Udp UM U P Rows Addr} {now token : U64}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (wcLog : List ColdWildcardEvent) {failed : List Usize}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n s l h q tagged tracked refusal)
    (list : UdpRowsWhere mem s.rows n (udpLookupLost token) failed)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token = ok marked)
    (drain : UdpSendErrorDrain mem now marked out) :
    let added := coldWildcardFailedLookupEvents token s.send_error_at s.send_error refusal failed
    ∃ q', q'.live = q.live ∧ ColdWildcardManyTableState mem c₀ facts₀ n out (l ++ added.ordinary)
      (h ++ added.pulls) q' ((udpHeadsRemoved failed tagged).map (pendingAfterFailedV6 token))
      (tracked.map fun t => t.settled.behindHeads failed) none (wcLog ++ added.wildcards) := by
  intro added
  have marksTag : ∀ e, (pendingAfterFailedV6 token e).1 = e.1 := fun _ => rfl
  cases st.failed_v6 (now := now) storage.rows run with
  | marked stays fields marks state =>
    obtain ⟨found, after⟩ := UdpRowsWhere.exists_list mem marked.rows n (· = .Failed)
    obtain rfl := (after.before_marks marks).unique list
    cases owed : s.send_error with
    | some why =>
      have owed' : marked.send_error = some why := by rw [fields]; exact owed
      have slot : marked.send_error_at = s.send_error_at := by rw [fields]
      -- No wildcard has a source chosen while a report is owed.
      have settled : ∀ t ∈ tracked, t.settled = t := fun t ht => by
        have phase := st.body.queuedPhase t ht
        obtain ⟨occ, pos, p⟩ := t
        cases p with
        | prepared _ => have := phase.2.2.1; rw [owed] at this; cases this
        | _ => rfl
      obtain ⟨q', live, final⟩ := state.drain_failed storage (wcLog := wcLog) owed' after drain
      refine ⟨q', live, ?_⟩
      rw [← udpHeadsRemoved_map _ marksTag,
        List.map_congr_left (l := tracked) (g := (·.behindHeads found)) fun t ht => by rw [settled t ht]]
      simpa only [added, coldWildcardFailedLookupEvents, ColdWildcardEgressEvents.append, slot, owed, List.nil_append,
        List.append_assoc] using final
    | none =>
      have free : marked.send_error = none := by rw [fields]; exact owed
      obtain rfl := st.refusal_none owed
      have none_ : found = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by
        obtain ⟨inside, sock, read, _, waits⟩ := (list.mem_iff i).mp hi
        have errors : q.res.udp.errors = [] := by
          have := st.body.report; rw [ColdWildcardManyReport, owed] at this; exact this
        rcases waits with waits | waits
        · exact st.body.not_failed errors (st.slotSound owed) inside read waits
        · exact (stays.resolve_left (fun h => h owed)) i sock read waits
      cases drain with
      | step owed' => rw [free] at owed'; cases owed'
      | done _ =>
        subst none_
        have table := state.toTableState free wcLog
        refine ⟨{ q with res := { q.res with
          pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }, rfl, ?_⟩
        have final : ColdWildcardManyTableState mem c₀ facts₀ n marked _ _ _ _ (tracked.map (·.settled)) none wcLog :=
          ⟨table.run, table.kept, table.notUnfit, table.body.settled, table.slotSound⟩
        simpa [added, coldWildcardFailedLookupEvents, ColdWildcardEgressEvents.append, owed,
          coldWildcardOwedReportEvents, ColdWildcardEgressEvents.empty, udpFailedRowsEvents, udpHeadsRemoved,
          ColdWildcardTracked.behindHeads] using final
  | dropped i sock tx' m rest met pay earlier later packet free noRefusal inside read waits first split
      head waiting sent behind before _ fields count rowAt rowOther state =>
    subst noRefusal
    have owed' : marked.send_error = some .AddressUnreachable6 := by rw [fields]
    have slot : marked.send_error_at = i := by rw [fields]
    obtain ⟨found, tail⟩ := UdpRowsWhere.exists_list mem marked.rows n (· = .Failed)
    have errors : q.res.udp.errors = [] := by
      have := st.body.report; rw [ColdWildcardManyReport, free] at this; exact this
    obtain ⟨after, marks, _⟩ := udp_failed_v6_marks (now := now) (udpRowsOkOfLawful storage.rows) st.body.count run
    have fresh : i ∉ found := fun h => by
      obtain ⟨_, sk, read', _, failed'⟩ := (tail.mem_iff i).mp h
      obtain rfl := Option.some.inj (Library.ok_inj (rowAt.symm.trans read'))
      cases failed'
    have whole : UdpRowsWhere mem after n (· = .Failed) (i :: found) :=
      tail.cons inside (marks.fwd read) (fun h0 => by
          have := before.len
          rw [show sock.tx.len = 0#usize from h0] at this; simp at this)
        (markResolutionFailed_eq_failed.mpr (.inr waits))
        (fun j sk below read' _ failed' => by
          obtain ⟨old, here, rfl⟩ := marks.back read'
          rcases markResolutionFailed_eq_failed.mp failed' with older | waits'
          · exact st.body.not_failed errors (st.slotSound free) (by omega) here older
          · exact first j old below here waits')
        rowAt (by simp) (fun j ne => (rowOther j ne).trans (marks.row j).symm)
    obtain rfl := (whole.before_marks marks).unique list
    obtain ⟨q', live, final⟩ := state.drain_failed storage (wcLog := wcLog) owed' tail drain
    refine ⟨q', live, ?_⟩
    rw [split, udpHeadsRemoved_cons head, ← udpHeadsRemoved_map _ marksTag]
    have behind' : ∀ t ∈ tracked.map (·.settled), t.occ.slot = i → 0 < t.pos := fun t ht => by
      obtain ⟨old, member, rfl⟩ := List.mem_map.mp ht; exact behind old member
    rw [coldWildcardAfterDrops_behind behind', List.map_map, List.map_map] at final
    rw [List.map_congr_left (l := tracked) fun t _ => (ColdWildcardTracked.behindHeads_cons fresh t.settled).symm]
    simpa [added, coldWildcardFailedLookupEvents, ColdWildcardEgressEvents.append, slot, free,
      coldWildcardOwedReportEvents, ColdWildcardEgressEvents.empty, udpFailedRowsEvents, ipSendRefusalOf,
      coldWildcardRefillEvent, Function.comp_def] using final

theorem coldWildcardMany_socket_failed_v6_refuses
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {before after : Socks} {now token : U64}
    {history : ColdWildcardEgressHistory} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (count : before.udp.count = n)
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n before.udp.udp
      history.events.ordinary history.events.pulls q tagged history.tracked history.refusal)
    (run : (socketUpper tcp udp).failed_v6 before now token = ok after) :
    ∃ failed q', ColdWildcardLookupRefused udp c₀ facts₀ n now token history q q' tagged before after failed := by
  obtain ⟨marked, _, native, drain, counted⟩ := socket_failed_v6_fields tcp udp entries run
  obtain ⟨failed, list, reports, gone⟩ := udp_failed_v6_reports_of_run (udpRowsOkOfLawful storage.rows)
    st.body.count st.notUnfit native drain
  obtain ⟨q', live, state⟩ := failed_lookup_state storage history.events.wildcards st list native drain
  have free : after.udp.udp.send_error = none := by rw [gone.fields]
  have errors : q'.res.udp.errors = [] := by
    have := state.body.report; rw [ColdWildcardManyReport, free] at this; exact this
  rw [failed_notice_changes_none fun e he => state.slotSound errors e.2 (by
    rw [← state.body.queueMap]; exact List.mem_map_of_mem he)] at state
  have others : ∀ i, i ∉ failed → pendingAtRow i (udpHeadsRemoved failed tagged) = pendingAtRow i tagged :=
    fun i hi => by rw [pendingAtRow_headsRemoved i list.nodup, ite_eq_right hi]
  refine ⟨failed, q', {
    rows := list, reports := ⟨marked, native, reports⟩, native := gone, others, live, state
    refused := fun i hi => ?_
    stillWaits := fun i hop packet ne w => ?_
    at_ := ⟨counted.trans count, .inl ⟨q', _, state⟩⟩ }⟩
  · obtain ⟨inside, sock, read, _, waits⟩ := (list.mem_iff i).mp hi
    obtain ⟨_, ordinary, packet, first, status⟩ := st.body.ordinary_head inside read (by
      rcases waits with waits | waits <;> rw [waits] <;> simp)
    refine ⟨ordinary, packet, ?_, ?_⟩
    · rw [pendingAtRow_headsRemoved i list.nodup, ite_eq_left hi]
      exact (List.cons_head?_tail first).symm
    · rcases waits with waits | waits
      · rw [waits] at status; exact .inr status.failed_token
      · rw [waits] at status
        generalize packet.resolution = r at status
        cases status; exact .inl rfl
  · obtain ⟨⟨sock, read, nonempty, waits⟩, first, waiting, ordinary⟩ := w
    have kept : i ∉ failed := fun hi => by
      obtain ⟨_, sk, read', _, lost⟩ := (list.mem_iff i).mp hi
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
      rw [waits] at lost
      rcases lost with lost | lost
      · cases lost
      · exact ne (WaitV6.Resolving.inj lost)
    refine ⟨⟨markResolutionFailed token sock, ?_, nonempty, ?_⟩, by rw [others i kept]; exact first, waiting,
      by rw [behindHeads_at failed _ kept]; exact ordinary⟩
    · rw [gone.other i kept, read, Std.bind_ok, Option.map_some]
    · simp only [markResolutionFailed, waits, ite_eq_right ne]

/-- With no report owed before, the refused packets are exactly the ones that wait
for `token`. -/
theorem ColdWildcardLookupRefused.exactly_waiting {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {now token : U64} {history : ColdWildcardEgressHistory}
    {q q' : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {before after : Socks}
    {failed : List Usize}
    (done : ColdWildcardLookupRefused udp c₀ facts₀ n now token history q q' tagged before after failed)
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n before.udp.udp
      history.events.ordinary history.events.pulls q tagged history.tracked history.refusal)
    (free : before.udp.udp.send_error = none) (i : Usize) :
    i ∈ failed ↔ i.val < n.val ∧ ∃ packet,
      ColdWildcardOrdinaryWaiting udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp tagged
        history.tracked i token packet := by
  rw [done.rows.mem_iff i]
  refine and_congr_right fun inside => ⟨?_, ?_⟩
  · rintro ⟨sock, read, _, waits⟩
    have errors : q.res.udp.errors = [] := by
      have := st.body.report
      rw [st.refusal_none free, ColdWildcardManyReport, free] at this; exact this
    exact st.body.ordinary_waiting inside read
      (waits.resolve_left (st.body.not_failed errors (st.slotSound free) inside read))
  · rintro ⟨_, ⟨sock, read, nonempty, waits⟩, _⟩
    exact ⟨sock, read, nonempty, .inr waits⟩

#print axioms coldWildcardMany_socket_failed_v6_refuses
#print axioms ColdWildcardLookupRefused.exactly_waiting

end StackGlue.Poll
