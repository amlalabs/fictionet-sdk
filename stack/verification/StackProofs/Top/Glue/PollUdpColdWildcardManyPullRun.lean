import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailed
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwed
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuiet
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunFacts
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunNative
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPullRun

/-! # The native UDP drain with any number of queued cold wildcards

Any finite run of `Udp.pull` from `ColdWildcardManyOwingState`, the state a failed
IPv6 lookup can leave, ends in a state of the many-wildcard table with no wildcard
refusal pending. `ColdWildcardManyRel` is the case of no failed head behind the
owed report. `SocketSet.pull_transports` also leaves the `send_error` slot empty. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- A state of the many-wildcard table is one in which failed heads may wait. -/
theorem ColdWildcardManyTableState.toOwing {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked refusal wcLog) :
    ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal :=
  ⟨st.run, st.kept, st.notUnfit, st.body, fun _ => st.slotSound⟩

/-- With no SEND error owed, no wildcard refusal is pending. -/
theorem ColdWildcardManyOwingState.refusal_none {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (free : u.send_error = none) : refusal = none := by
  cases refusal with
  | none => rfl
  | some _ => have owed := st.body.report.1; rw [free] at owed; cases owed

/-- With no SEND error owed, the two table states say the same. -/
theorem ColdWildcardManyOwingState.toTableState {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (free : u.send_error = none) (wcLog : List ColdWildcardEvent) :
    ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked refusal wcLog :=
  ⟨st.run, st.kept, st.notUnfit, st.body, st.slotSound free⟩

/-- One actual pull, with or without a SEND error owed. -/
theorem ColdWildcardManyOwingState.pull_of_run
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {now : U64} {p : layer.Pulled Ab}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (wcLog : List ColdWildcardEvent)
    (run : (UdpTakes mem).pull u now = ok (p, u')) :
    ∃ b source, b.u = u' ∧ b.refusal = none ∧ b.Table mem c₀ facts₀ n ∧
      ColdWildcardManyPullMove mem c₀ facts₀ n now
        ⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩ p b source := by
  cases free : u.send_error with
  | some why =>
    have atRow : u.send_error_at ≠ UNFIT := st.notUnfit.resolve_left (by rw [free]; simp)
    obtain ⟨answer, _, l₁, h₁, q₁, wcLog₁, taken, refill⟩ :=
      st.body.pull_send_error (udpRowsOkOfLawful storage.rows) wcLog st.run st.kept atRow free run
    cases refill with
    | empty noneFailed frame state =>
      exact ⟨_, _, rfl, rfl, state, .reported u' why l₁ h₁ q₁ wcLog₁ free answer taken noneFailed frame⟩
    | lookupFailed d packet token earlier later inside first gone ordinary _ behind split head failed _
        frame state =>
      exact ⟨_, _, rfl, rfl, state, .reportedRefilled u' why l₁ h₁ q₁ wcLog₁ d packet token earlier later
        free answer taken inside first gone ordinary behind split head failed frame⟩
  | none =>
    obtain ⟨rfl, outcome⟩ := coldWildcardManyTable_pull_no_send_error_of_run storage hSendFacts
      (st.toTableState free wcLog) free run
    cases outcome with
    | noSender answer select state =>
      exact ⟨_, _, rfl, rfl, state, .quiet u' free rfl answer select.frame select.rows⟩
    | readyHead _ _ answer select _ _ state =>
      exact ⟨_, _, rfl, rfl, state, .quiet u' free rfl answer select.frame select.rows⟩
    | waiting _ _ answer _ _ _ _ _ frame _ _ rows state =>
      exact ⟨_, _, rfl, rfl, state, .quiet u' free rfl answer frame rows⟩
    | ordinaryRefused i s1 earlier later packet why q' answer select split first behind dropped live host state =>
      rw [List.map_map] at state
      exact ⟨_, _, rfl, rfl, state, .ordinaryRefused u' s1 i earlier later packet why q' free rfl answer
        select split first (fun t ht => behind t.settled (List.mem_map_of_mem ht)) dropped live host⟩
    | wildcardRefused _ s1 _ _ answer select split head others behind unfit dropped state =>
      obtain ⟨before, tail, rfl, rfl, tail'⟩ := List.map_eq_append_iff.mp split
      obtain ⟨t, after, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp tail'
      rw [← List.map_append, List.map_map] at state
      exact ⟨_, _, rfl, rfl, state, .wildcardRefused u' s1 t before after free rfl answer select rfl head
        (fun w hw => others w.settled (List.mem_map_of_mem hw)) (fun w hw => behind w.settled (List.mem_map_of_mem hw))
        unfit dropped⟩

/-- Any finite run of actual pulls. -/
theorem ColdWildcardManyOwingState.pull_run
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)} {now : U64}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (wcLog : List ColdWildcardEvent) (run : UdpPullRun mem now u u') :
    ∃ b obs, b.u = u' ∧ b.refusal = none ∧ b.Table mem c₀ facts₀ n ∧
      ColdWildcardManyPullTrace mem c₀ facts₀ n now
        ⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩ b obs ∧
      ColdWildcardManyPullTotals ⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩ b obs := by
  suffices ∃ b obs, b.u = u' ∧ b.refusal = none ∧ b.Table mem c₀ facts₀ n ∧
      ColdWildcardManyPullTrace mem c₀ facts₀ n now
        ⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩ b obs by
    obtain ⟨b, obs, native, noRefusal, table, trace⟩ := this
    exact ⟨b, obs, native, noRefusal, table, trace, trace.totals⟩
  induction run generalizing l h q tagged tracked refusal wcLog with
  | nil idle =>
    obtain ⟨free, _⟩ := udp_pull_nothing_no_error mem idle
    exact ⟨_, [], rfl, st.refusal_none free, st.toTableState free wcLog, .done _⟩
  | single native =>
    obtain ⟨b, source, rfl, noRefusal, table, move⟩ := st.pull_of_run storage hSendFacts wcLog native
    exact ⟨b, _, rfl, noRefusal, table, .step native move table (.done b)⟩
  | cons native _ ih =>
    obtain ⟨mid, source, rfl, _, table, move⟩ := st.pull_of_run storage hSendFacts wcLog native
    obtain ⟨b, obs, last, noRefusal, final, trace⟩ := ih table.toOwing mid.wcLog
    exact ⟨b, _, last, noRefusal, final, .step native move table trace⟩

/-- The same from `ColdWildcardManyRel`. -/
theorem coldWildcardMany_pull_run_of_run
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n u l h tracked refusal wcLog)
    (run : UdpPullRun mem now u u') :
    ∃ q tagged b obs,
      ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked refusal wcLog ∧
      b.u = u' ∧ ColdWildcardManyRel mem c₀ facts₀ n u' b.l b.h b.tracked none b.wcLog ∧
      ColdWildcardManyPullTrace mem c₀ facts₀ n now
        ⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩ b obs ∧
      ColdWildcardManyPullTotals ⟨u, l, h, q, tagged, tracked, refusal, wcLog⟩ b obs := by
  obtain ⟨q, tagged, table⟩ := rel
  obtain ⟨b, obs, rfl, noRefusal, final, trace, totals⟩ := table.toOwing.pull_run storage hSendFacts wcLog run
  exact ⟨q, tagged, b, obs, table, rfl, ⟨b.q, b.tagged, noRefusal ▸ final⟩, trace, totals⟩

/-- Nothing tracked and no wildcard refusal pending: the ordinary relation before
and after, and every answer is an item of its history. -/
theorem coldWildcardMany_pull_run_untracked
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {now : U64}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n u l h) (run : UdpPullRun mem now u u') :
    ∃ (el : List RetainedUdpEvent) (obs : List (layer.Pulled Ab × ColdWildcardPullSource)),
      RetainedUdpBundleRel mem c₀ facts₀ n u' (l ++ el) (h ++ obs.flatMap fun o => pulled o.1) ∧
      ∀ o ∈ obs, (o.2 = .silent ∧ o.1 = .Nothing) ∨ (o.2 = .ordinary ∧ ∃ report, o.1 = .Up report) := by
  obtain ⟨q, tagged, b, obs, _, rfl, final, _, totals⟩ := coldWildcardMany_pull_run_of_run storage hSendFacts
    ((coldWildcardMany_nil_iff (wcLog := [])).mpr rel) run
  obtain ⟨el, events⟩ := totals.events
  have untracked : b.tracked = [] := by simpa using totals.order
  have noneOwed := totals.owed
  have noneLeaves := totals.wildcards
  simp only [List.map_nil, untracked, List.append_nil, List.nil_perm, List.filterMap_eq_nil_iff] at noneLeaves
  simp only [Option.toList_none, ite_self, List.filterMap_eq_nil_iff] at noneOwed
  have sources : ∀ o ∈ obs, (o.2 = .silent ∧ o.1 = .Nothing) ∨
      (o.2 = .ordinary ∧ ∃ report, o.1 = .Up report) := fun o ho => by
    have answer := totals.answers o ho
    have leaves := noneLeaves o ho
    have owed := noneOwed o ho
    cases source : o.2 with
    | silent => rw [source] at answer; exact .inl ⟨rfl, answer⟩
    | ordinary => rw [source] at answer; exact .inr ⟨rfl, answer⟩
    | queued _ => rw [source] at leaves; cases leaves
    | unsent _ _ => simp only [source] at owed; cases owed
  refine ⟨el, obs, ?_, sources⟩
  have history : b.h = h ++ obs.flatMap fun o => pulled o.1 := by
    rw [totals.history]
    congr 1
    refine List.flatMap_congr fun o ho => ?_
    rcases sources o ho with ⟨source, answer⟩ | ⟨source, _⟩
    · rw [source, answer]; rfl
    · rw [source]; rfl
  rw [← events, ← history]
  rw [untracked] at final
  exact coldWildcardMany_nil_iff.mp final

section SocketPull

variable {TM TE B G C O UE : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The actual `UdpSockets.pull_all`. -/
theorem ColdWildcardManyOwingState.pull_all (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {before after : sockets.udp.UdpSockets UM UE U P Rows Addr}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)} {now : U64}
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n before.udp
      l h q tagged tracked refusal)
    (wcLog : List ColdWildcardEvent)
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp before now = ok (handed, after)) :
    after.udp.send_error = none ∧
    ∃ b obs, b.u = after.udp ∧ b.refusal = none ∧
      b.Table udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ∧
      ColdWildcardManyPullTrace udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n now
        ⟨before.udp, l, h, q, tagged, tracked, refusal, wcLog⟩ b obs ∧
      ColdWildcardManyPullTotals ⟨before.udp, l, h, q, tagged, tracked, refusal, wcLog⟩ b obs := by
  obtain ⟨_, last⟩ := udp_pull_all_last udp run
  exact ⟨(udp_pull_nothing_no_error _ last).2,
    st.pull_run storage hSendFacts wcLog (udp_pull_all_to_run udp run).1⟩

/-- The actual `SocketSet.pull_transports`. Afterwards no SEND error is owed, so
the weaker state never survives it. If it makes no UDP call, none was owed before,
and nothing changes. -/
theorem ColdWildcardManyOwingState.pull_transports
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {before after : Socks} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)} {now : U64}
    (st : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      before.udp.udp l h q tagged tracked refusal)
    (wcLog : List ColdWildcardEvent)
    (run : sockets.upper.SocketSet.pull_transports tcp udp before now = ok after) :
    after.udp.udp.send_error = none ∧
    ∃ b obs, b.u = after.udp.udp ∧ b.refusal = none ∧
      b.Table udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ∧
      ColdWildcardManyPullTrace udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n now
        ⟨before.udp.udp, l, h, q, tagged, tracked, refusal, wcLog⟩ b obs ∧
      ColdWildcardManyPullTotals ⟨before.udp.udp, l, h, q, tagged, tracked, refusal, wcLog⟩ b obs ∧
      (after.udp_quiet = true → before.udp.udp.send_error = none ∧ refusal = none ∧
        after.udp = before.udp ∧ obs = [] ∧
        b = ⟨before.udp.udp, l, h, q, tagged, tracked, refusal, wcLog⟩) := by
  obtain ⟨free, quiet⟩ := socket_pull_transports_no_error tcp udp run
  refine ⟨free, ?_⟩
  rcases socket_pull_transports_udp_run tcp udp run with ⟨isQuiet, kept⟩ | ⟨notQuiet, drain⟩
  · have before := quiet isQuiet
    exact ⟨_, [], by rw [kept], st.refusal_none before, st.toTableState before wcLog, .done _,
      (ColdWildcardManyPullTrace.done (mem := udp.fictionet_layer_udpmemoryMemoryInst) (c₀ := c₀)
        (facts₀ := facts₀) (n := n) (now := now) _).totals,
      fun _ => ⟨before, st.refusal_none before, kept, rfl, rfl⟩⟩
  · obtain ⟨b, obs, native, noRefusal, table, trace, totals⟩ := st.pull_run storage hSendFacts wcLog drain
    exact ⟨b, obs, native, noRefusal, table, trace, totals, fun h => by rw [notQuiet] at h; cases h⟩

/-- The same from `ColdWildcardManyRel`, in relation form. -/
theorem coldWildcardMany_pull_transports_of_run
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {before after : Socks} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64}
    (rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      before.udp.udp l h tracked refusal wcLog)
    (run : sockets.upper.SocketSet.pull_transports tcp udp before now = ok after) :
    after.udp.udp.send_error = none ∧
    ∃ q tagged b obs,
      ColdWildcardManyTableState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
        before.udp.udp l h q tagged tracked refusal wcLog ∧
      b.u = after.udp.udp ∧
      ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
        after.udp.udp b.l b.h b.tracked none b.wcLog ∧
      ColdWildcardManyPullTrace udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n now
        ⟨before.udp.udp, l, h, q, tagged, tracked, refusal, wcLog⟩ b obs ∧
      ColdWildcardManyPullTotals ⟨before.udp.udp, l, h, q, tagged, tracked, refusal, wcLog⟩ b obs := by
  obtain ⟨q, tagged, table⟩ := rel
  obtain ⟨free, b, obs, native, noRefusal, final, trace, totals, _⟩ :=
    table.toOwing.pull_transports tcp udp storage hSendFacts wcLog run
  exact ⟨free, q, tagged, b, obs, table, native,
    ⟨b.q, b.tagged, native ▸ noRefusal ▸ final⟩, trace, totals⟩

end SocketPull

#print axioms ColdWildcardManyOwingState.pull_of_run
#print axioms ColdWildcardManyOwingState.pull_run
#print axioms ColdWildcardManyOwingState.pull_all
#print axioms ColdWildcardManyOwingState.pull_transports
#print axioms coldWildcardMany_pull_run_of_run
#print axioms coldWildcardMany_pull_run_untracked
#print axioms coldWildcardMany_pull_transports_of_run

end StackGlue.Poll
