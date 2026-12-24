import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingPublicIngressDrain
import StackProofs.Top.Glue.PollUdpColdWildcardManyOrdinaryWaitResolution
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingFailed

/-! # A failed lookup refuses the first entry of exactly the rows that wait for it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ResolvingFailedRows

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsRr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A row with a lookup holds an entry, and its native wait is that lookup. -/
private theorem waiting_row {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n s l h q tagged tracked lookups refusal) {i : Usize}
    (some_ : lookups i ≠ .none) : i.val < n.val ∧ ∃ sock, (uRowsRr mem).row s.rows i = ok (some sock) ∧
      sock.tx.len ≠ 0#usize ∧ sock.wait_v6 = (lookups i).native := by
  obtain ⟨t, ht, rfl, pos, _⟩ := st.body.lookupHead i some_
  obtain ⟨inside, sock, read⟩ := st.body.present t ht
  refine ⟨inside, sock, read, fun empty => ?_, st.body.waiting some_ read⟩
  obtain ⟨es, met, pay, tx⟩ := (st.body.fifo _ sock inside read).tx
  obtain ⟨m, _, at_, _, _⟩ := tx.wildcards t ht rfl
  have len := tx.view.len
  rw [pos] at at_
  rw [empty] at len
  cases es with
  | nil => cases at_
  | cons _ _ => simp at len

/-- With no report owed, no first entry has a failed lookup. -/
private theorem none_failed {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (rows : RowsOk (uRowsRr mem))
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n s l h q tagged tracked lookups refusal)
    (free : s.send_error = none) {i : Usize} {sock : Socket U P} (inside : i.val < n.val)
    (read : (uRowsRr mem).row s.rows i = ok (some sock)) : sock.wait_v6 ≠ .Failed := by
  intro lost
  by_cases idle : lookups i = .none
  · obtain ⟨p, cleared, stP⟩ := st.ready rows
    have freeP : p.send_error = none := cleared.choice.2.trans free
    have errors : q.res.udp.errors = [] := by
      have := stP.body.report
      rw [stP.refusal_none freeP, ColdWildcardManyReport, freeP] at this; exact this
    exact stP.body.not_failed errors (stP.slotSound freeP) inside (by rw [cleared.same_row rows idle]; exact read) lost
  · rw [st.body.waiting idle read] at lost
    obtain ⟨hop, failed⟩ := ColdWildcardLookup.native_failed lost
    exact st.lookupSound free i hop failed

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

/-- What the socket call did to the UDP table, with the state after it. -/
private theorem failed_lookup_state {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {marked out : UdpState} {now token : U64} (storage : UdpStorageLaws mem)
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n s l h q tagged tracked lookups refusal)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token = ok marked)
    (drain : UdpSendErrorDrain mem now marked out) (empty : out.send_error = none) :
    ∃ failed, UdpRowsWhere mem s.rows n (udpLookupLost token) failed ∧ ∃ q',
      ColdWildcardManyResolvingState mem c₀ facts₀ n out
        (l ++ (((ColdWildcardEgressEvents.append ⟨[retainedFailedV6 token], [.failed token.val], []⟩
          (coldWildcardOwedReportEvents s.send_error_at s.send_error refusal)).append
          (coldWildcardFailedRowsEvents tracked failed)).ordinary))
        (h ++ (((ColdWildcardEgressEvents.append ⟨[retainedFailedV6 token], [.failed token.val], []⟩
          (coldWildcardOwedReportEvents s.send_error_at s.send_error refusal)).append
          (coldWildcardFailedRowsEvents tracked failed)).pulls)) q'
        (coldWildcardOrdinaryLeft tracked failed tagged) (coldWildcardHeadsGone failed (tracked.map (·.settled)))
        (fun i => ((lookups i).fail token).drained) none := by
  have rows := udpRowsOkOfLawful storage.rows
  -- The notice leaves no mark on the packets that stay.
  have clean : ∀ {l h q' tracked' lookups'} {failed : List Usize},
      ColdWildcardManyResolvingState mem c₀ facts₀ n out l h q'
        (coldWildcardOrdinaryLeft tracked failed (tagged.map (pendingAfterFailedV6 token))) tracked' lookups' none →
      ColdWildcardManyResolvingState mem c₀ facts₀ n out l h q'
        (coldWildcardOrdinaryLeft tracked failed tagged) tracked' lookups' none := by
    intro l h q' tracked' lookups' failed state
    have eq : coldWildcardOrdinaryLeft tracked failed (tagged.map (pendingAfterFailedV6 token)) =
        (coldWildcardOrdinaryLeft tracked failed tagged).map (pendingAfterFailedV6 token) :=
      udpHeadsRemoved_map (pendingAfterFailedV6 token) (fun _ => rfl) _ _
    rw [eq] at state
    have errors : q'.res.udp.errors = [] := by
      have := state.body.report; rw [ColdWildcardManyReport, empty] at this; exact this
    rwa [failed_notice_changes_none fun e he => state.slotSound empty errors e.2 (by
      rw [← state.body.queueMap]; exact List.mem_map_of_mem he)] at state
  have settledRows : ∀ failed, coldWildcardFailedRowsEvents (tracked.map (·.settled)) failed =
      coldWildcardFailedRowsEvents tracked failed ∧ ∀ tagged,
      coldWildcardOrdinaryLeft (tracked.map (·.settled)) failed tagged =
        coldWildcardOrdinaryLeft tracked failed tagged := by
    have occ : ∀ i, coldWildcardOccAt (tracked.map (·.settled)) i 0 = coldWildcardOccAt tracked i 0 := fun i => by
      unfold coldWildcardOccAt
      rw [List.find?_map, Option.map_map]; rfl
    intro failed
    refine ⟨?_, fun tagged => ?_⟩
    · unfold coldWildcardFailedRowsEvents coldWildcardFailedRowEvents; simp only [occ]
    · unfold coldWildcardOrdinaryLeft; simp only [coldWildcardAt_eq_isSome, occ]
  cases st.failed_v6 storage.rows run with
  | owed occupied fields marks state =>
    obtain ⟨why, owed⟩ := Option.ne_none_iff_exists'.mp occupied
    have owed' : marked.send_error = some why := by rw [fields]; exact owed
    have slot : marked.send_error_at = s.send_error_at := by rw [fields]
    obtain ⟨failed, list, q', final⟩ := state.drain_failed_lookup storage owed' drain
    -- No wildcard has a source chosen while a report is owed.
    have settled : tracked.map (·.settled) = tracked := by
      refine (List.map_congr_left fun t ht => ?_).trans (List.map_id tracked)
      have phase := st.body.queuedPhase t ht
      obtain ⟨occ, pos, p⟩ := t
      cases p with
      | prepared _ => have := phase.2.2.1; rw [owed] at this; cases this
      | _ => rfl
    refine ⟨failed, list.before_marks marks, q', ?_⟩
    rw [settled]
    simpa only [ColdWildcardEgressEvents.append, owed, slot, List.append_assoc] using clean final
  | free idle noRefusal marks rowsMarked refill =>
    obtain ⟨scanned, marks', scan⟩ := udp_failed_v6_marks (now := now) rows st.body.count run
    have same_ : ({ s with rows := scanned } : UdpState) =
        { ({ s with rows := marks } : UdpState) with rows := scanned, send_error := none } := by rw [← idle]
    rw [same_] at scan
    have ordered : (tracked.map (·.settled)).Pairwise
        fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos := List.pairwise_map.mpr st.body.ordered
    obtain ⟨failed, list, q', final⟩ := refill.drained storage drain ordered
      ⟨scanned, fun i => (marks'.row i).trans (rowsMarked.row i).symm, marks'.count.trans st.body.count, scan⟩
    refine ⟨failed, list.before_marks rowsMarked, q', ?_⟩
    rw [(settledRows failed).1, (settledRows failed).2] at final
    simpa only [ColdWildcardEgressEvents.append, idle, coldWildcardOwedReportEvents, ColdWildcardEgressEvents.empty,
      List.append_nil, List.append_assoc] using clean final

end ResolvingFailedRows

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
variable {tagged : List (Usize × Udp.Host.PendingSend)}

/-- The literal socket-layer `failed_v6`, from any lookups and with the report
slot free or taken. -/
theorem coldWildcardResolving_socket_failed_v6_refuses
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} {now token : U64} (initial : history.AtQueued udp c₀ facts₀ n before tagged)
    (run : (socketUpper tcp udp).failed_v6 before now token = ok after) :
    ∃ failed reports, ColdWildcardResolvingLookupRefused udp c₀ facts₀ n now token history tagged before after
      failed reports := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨count, logged, q, st⟩ := initial
  obtain ⟨marked, native, drain, arrived, noted⟩ := socket_failed_v6_entries tcp udp entries run
  obtain ⟨failed, list, reports, gone⟩ :=
    udp_failed_v6_reports_of_run rows st.body.count native drain
  obtain ⟨_, list', q', state⟩ := failed_lookup_state storage st native drain (by rw [gone.fields])
  obtain rfl := list.unique list'
  have entriesNoted := noted _ reports
  have idle : ∀ {i}, coldWildcardAt history.base.tracked i 0 = false → history.lookups i = .none := fun {i} top => by
    by_contra some_
    obtain ⟨t, ht, slot, pos, _⟩ := st.body.lookupHead i some_
    rw [coldWildcardAt_iff.mpr ⟨t, ht, slot, pos⟩] at top; cases top
  have wildcards : ∀ i ∈ failed, coldWildcardAt history.base.tracked i 0 = true →
      history.lookups i = .resolving token ∨ ∃ hop, history.lookups i = .failed hop := fun i hi top => by
    obtain ⟨inside, sock, read, nonempty, lost⟩ := (list.mem_iff i).mp hi
    have head := st.body.heads i sock inside read nonempty
    rw [ite_eq_left top] at head
    rw [head] at lost
    cases l : history.lookups i with
    | none => rw [l] at lost; rcases lost with lost | lost <;> cases lost
    | failed hop => exact .inr ⟨hop, rfl⟩
    | resolving hop =>
      rw [l] at lost
      rcases lost with lost | lost
      · cases lost
      · exact .inl (by rw [WaitV6.Resolving.inj lost])
  have lookups : ∀ i, ((history.lookups i).fail token).drained = if i ∈ failed then .none else history.lookups i := by
    intro i
    by_cases hi : i ∈ failed
    · rw [ite_eq_left hi]
      cases top : coldWildcardAt history.base.tracked i 0 with
      | false => rw [idle top]; rfl
      | true =>
        rcases wildcards i hi top with l | ⟨hop, l⟩ <;> rw [l]
        · simp [ColdWildcardLookup.fail, ColdWildcardLookup.drained]
        · rfl
    · rw [ite_eq_right hi]
      by_cases l : history.lookups i = .none
      · rw [l]; rfl
      · obtain ⟨inside, sock, read, nonempty, waits⟩ := waiting_row st l
        have stays : ¬ udpLookupLost token sock.wait_v6 := fun lost =>
          hi ((list.mem_iff i).mpr ⟨inside, sock, read, nonempty, lost⟩)
        rw [waits] at stays
        cases l' : history.lookups i with
        | none => rfl
        | failed _ => rw [l'] at stays; exact (stays (.inl rfl)).elim
        | resolving hop =>
          rw [l'] at stays
          have other : hop ≠ token := fun h => stays (.inr (by rw [h]; rfl))
          simp [ColdWildcardLookup.fail, ColdWildcardLookup.drained, other]
  have nodup := list.nodup.filter fun i => !coldWildcardAt history.base.tracked i 0
  refine ⟨failed, _, {
    rows := list, reportsEq := rfl, pulled := ⟨marked, native, reports, arrived⟩, native := gone, entries := entriesNoted
    wildcards, lookups
    matching := fun free => ⟨list.ordered, fun i => (list.mem_iff i).trans (and_congr_right fun inside => ?_)⟩
    ordinary := fun i hi top => ?_
    ordinaryKept := fun i hi => ?_
    at_ := ⟨by rw [(entriesNoted (udpSizes after.udp.udp)).fields]; exact count, fun i hop some_ => ?_, q', state⟩ }⟩
  · exact ⟨fun ⟨sock, read, nonempty, lost⟩ =>
        ⟨sock, read, nonempty, lost.resolve_left (none_failed rows st free inside read)⟩,
      fun ⟨sock, read, nonempty, waits⟩ => ⟨sock, read, nonempty, .inr waits⟩⟩
  · obtain ⟨inside, sock, read, _, waits⟩ := (list.mem_iff i).mp hi
    obtain ⟨p, cleared, stP⟩ := st.ready rows
    obtain ⟨_, _, packet, first, status⟩ := stP.body.ordinary_head inside
      (by rw [cleared.same_row rows (idle top)]; exact read) (by
        rcases waits with waits | waits <;> rw [waits] <;> simp)
    refine ⟨packet, ?_, ?_⟩
    · unfold coldWildcardOrdinaryLeft
      rw [pendingAtRow_headsRemoved i nodup, ite_eq_left (List.mem_filter.mpr ⟨hi, by simp [top]⟩)]
      exact (List.cons_head?_tail first).symm
    · rcases waits with waits | waits
      · rw [waits] at status; exact .inr status.failed_token
      · rw [waits] at status
        generalize packet.resolution = r at status
        cases status; exact .inl rfl
  · unfold coldWildcardOrdinaryLeft
    rw [pendingAtRow_headsRemoved i nodup, ite_eq_right fun h => ?_]
    obtain ⟨member, ordinary⟩ := List.mem_filter.mp h
    rcases hi with hi | hi
    · exact hi member
    · simp [hi] at ordinary
  · change (((history.lookups i).fail token).drained).hop? = some hop at some_
    rw [lookups i] at some_
    by_cases hi : i ∈ failed
    · rw [ite_eq_left hi] at some_; cases some_
    · rw [ite_eq_right hi] at some_
      obtain ⟨t, ht, slot, pos, source, event⟩ := logged i hop some_
      refine ⟨t.settled, ?_, slot, pos, source, List.mem_append_left _ event⟩
      change t.settled ∈ coldWildcardAfterDrops (fun i => if i ∈ failed then 1 else 0)
        (history.base.tracked.map (·.settled))
      refine mem_coldWildcardAfterDrops.mpr ?_
      have gone0 : (if t.settled.occ.slot ∈ failed then 1 else 0) = 0 :=
        ite_eq_right (by rw [show t.settled.occ.slot = i from slot]; exact hi)
      rw [gone0]
      exact List.mem_map_of_mem ht

#print axioms coldWildcardResolving_socket_failed_v6_refuses

end StackGlue.Poll
