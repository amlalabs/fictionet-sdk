import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Effect.Sockets.TcpPullReports

/-! # `pull_reports` as host calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}
    {timed : Bool}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

variable (tcp) in
/-- The host calls of `pull_reports`, read off the loop's own end test: one "take a report" for each
`pull_one` the loop ran, each with what the host gave; the last is the one that gave nothing. -/
def tcpPullCalls (now : U64) (ts : TcpSocks) : Result (List (TcpSettleCall × TcpSettleAnswer)) := do
  let pulled ←
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      TcpMem ts.host now
  let one ← sockets.tcp.TcpSockets.pull_one tcp ts now
  if one.1 then do
    let rest ← tcpPullCalls now one.2
    ok ((.inr (.inr ()), .inr (.inr pulled.1)) :: rest)
  else ok [(.inr (.inr ()), .inr (.inr pulled.1))]
partial_fixpoint

/-- The loop makes the host calls `tcpPullCalls` names. -/
theorem tcp_reports_taken_calls {now : U64} {ts ts' : TcpSocks} (taken : StackEffect.ReportsTaken tcp now ts ts') :
    ∃ calls, tcpPullCalls tcp now ts = ok calls ∧
      TcpHostRan TcpMem laws mtu opens timed now (tcpAtMtu ts.host mtu) calls (tcpAtMtu ts'.host mtu) ∧
      ts'.host.device_mtu = ts.host.device_mtu := by
  have ignores := tcp_pull_ignores_mtu (mem := TcpMem) now
  induction taken with
  | @last s b none_ =>
    obtain ⟨pulled, host, pull, shape⟩ := StackEffect.tcpSockets_pull_one_iff.mp none_
    cases pulled with
    | Taken => obtain ⟨no, _⟩ := shape; cases no
    | Up notice => cases notice <;> (obtain ⟨no, _⟩ := shape; cases no)
    | Nothing =>
      obtain ⟨_, rfl⟩ := shape
      refine ⟨[(.inr (.inr ()), .inr (.inr .Nothing))], ?_,
        .call (question := .inr (.inr ())) (answer := .inr (.inr .Nothing)) trivial trivial ?_ (.nil _),
        ignores.keeps pull⟩
      · unfold tcpPullCalls
        simp only [pull, none_, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      · dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn]
        rw [ignores.at pull mtu, Std.bind_ok, Std.uncurry_apply_pair]
  | @more s mid b one rest ih =>
    obtain ⟨pulled, host, pull, shape⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
    have left : mid.host = host := by
      cases pulled with
      | Nothing => obtain ⟨no, _⟩ := shape; cases no
      | Taken => obtain ⟨_, rfl⟩ := shape; rfl
      | Up notice =>
        cases notice with
        | Readable _ => obtain ⟨_, rfl⟩ := shape; rfl
        | Refused _ => obtain ⟨_, rfl⟩ := shape; rfl
        | Report told =>
          obtain ⟨_, kept⟩ := shape
          obtain ⟨_, _, _, rfl⟩ := StackEffect.tcpSockets_keep_report_iff.mp kept
          rfl
    obtain ⟨calls, named, ran, kept⟩ := ih
    rw [left] at ran kept
    refine ⟨(.inr (.inr ()), .inr (.inr pulled)) :: calls, ?_,
      .call (question := .inr (.inr ())) (answer := .inr (.inr pulled)) trivial trivial ?_ ran,
      kept.trans (ignores.keeps pull)⟩
    · unfold tcpPullCalls
      simp only [pull, one, Std.bind_ok, ↓reduceIte, named]
    · dsimp only [TcpLayerTopJoin.tcpHostApiWithSettleOn]
      rw [ignores.at pull mtu, Std.bind_ok, Std.uncurry_apply_pair]

/-- `pull_reports` makes the host calls `tcpPullCalls` names. -/
theorem tcp_pull_reports_calls {ts ts' : TcpSocks} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp ts ts.now = ok (pulled, ts')) :
    ∃ calls, tcpPullCalls tcp ts.now ts = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ts calls ts' :=
  let ⟨calls, named, ran, kept⟩ :=
    tcp_reports_taken_calls (laws := laws) (mtu := mtu) (StackEffect.tcpSockets_pull_reports_taken run)
  ⟨calls, named, ran, .inl kept, (StackEffect.ClockKept.pull_reports_leaves rfl).of_run run⟩

/-- The entry of `slot` after TCP's host calls `calls`: each report pulled for `slot` is kept on it. -/
def tcpEntryAfterCalls (slot : Usize) (entry : sockets.TcpEntry)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) : sockets.TcpEntry :=
  calls.foldl (fun e call => match call with
    | (.inr (.inr ()), .inr (.inr (.Up (.Report told)))) =>
      if told.name.row = slot then StackEffect.entryReported e told.name told.report else e
    | _ => e) entry

theorem tcpEntryAfterCalls_nil (slot : Usize) (entry : sockets.TcpEntry) :
    tcpEntryAfterCalls slot entry [] = entry := rfl

theorem tcpEntryAfterCalls_append (slot : Usize) (entry : sockets.TcpEntry)
    (a b : List (TcpSettleCall × TcpSettleAnswer)) :
    tcpEntryAfterCalls slot entry (a ++ b) = tcpEntryAfterCalls slot (tcpEntryAfterCalls slot entry a) b :=
  List.foldl_append

theorem tcpEntryAfterCalls_of_no_reports (slot : Usize) (entry : sockets.TcpEntry)
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (none_ : ∀ c ∈ calls, ∀ told, c ≠ (.inr (.inr ()), .inr (.inr (.Up (.Report told))))) :
    tcpEntryAfterCalls slot entry calls = entry := by
  induction calls generalizing entry with
  | nil => rfl
  | cons head rest ih =>
    have hHead : (match head with
      | (.inr (.inr ()), .inr (.inr (.Up (.Report told)))) =>
        if told.name.row = slot then StackEffect.entryReported entry told.name told.report else entry
      | _ => entry) = entry := by
      rcases head with ⟨q, a⟩
      cases q with
      | inl _ => rfl
      | inr q =>
        cases q with
        | inl _ => rfl
        | inr u =>
          cases u
          cases a with
          | inl _ => rfl
          | inr a =>
            cases a with
            | inl _ => rfl
            | inr p =>
              cases p with
              | Up n =>
                cases n with
                | Report told => exact (none_ _ (List.mem_cons_self ..) told rfl).elim
                | _ => rfl
              | _ => rfl
    change tcpEntryAfterCalls slot _ rest = entry
    rw [hHead]
    exact ih entry (fun c hc => none_ c (List.mem_cons_of_mem _ hc))

theorem entryReported_keeps (e : sockets.TcpEntry)
    (socketName : fictionet_interface_streams.tcp.TcpName) (report : fictionet_interface_streams.tcp.TcpReport) :
    let e' := StackEffect.entryReported e socketName report
    e'.state = e.state ∧ e'.tag = e.tag ∧ e'.generation = e.generation ∧ e'.opened = e.opened ∧
      e'.listen = e.listen ∧ e'.settings = e.settings ∧ e'.room = e.room ∧ e'.room_epoch = e.room_epoch := by
  unfold StackEffect.entryReported
  split
  · cases report <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tcpEntryAfterCalls_keeps (slot : Usize) (entry : sockets.TcpEntry)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    let e' := tcpEntryAfterCalls slot entry calls
    e'.state = entry.state ∧ e'.tag = entry.tag ∧ e'.generation = entry.generation ∧ e'.opened = entry.opened ∧
      e'.listen = entry.listen ∧ e'.settings = entry.settings ∧ e'.room = entry.room ∧ e'.room_epoch = entry.room_epoch := by
  induction calls generalizing entry with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons head rest ih =>
    let mid := match head with
      | (.inr (.inr ()), .inr (.inr (.Up (.Report told)))) =>
        if told.name.row = slot then StackEffect.entryReported entry told.name told.report else entry
      | _ => entry
    have step : mid.state = entry.state ∧ mid.tag = entry.tag ∧ mid.generation = entry.generation ∧
        mid.opened = entry.opened ∧ mid.listen = entry.listen ∧ mid.settings = entry.settings ∧
        mid.room = entry.room ∧ mid.room_epoch = entry.room_epoch := by
      dsimp only [mid]
      split
      · split
        · exact entryReported_keeps entry _ _
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have tail := ih mid
    exact ⟨tail.1.trans step.1, tail.2.1.trans step.2.1, tail.2.2.1.trans step.2.2.1,
      tail.2.2.2.1.trans step.2.2.2.1, tail.2.2.2.2.1.trans step.2.2.2.2.1,
      tail.2.2.2.2.2.1.trans step.2.2.2.2.2.1, tail.2.2.2.2.2.2.1.trans step.2.2.2.2.2.2.1,
      tail.2.2.2.2.2.2.2.trans step.2.2.2.2.2.2.2⟩

private theorem list_set_opt_none' {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

private theorem list_set_opt_some' {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

private theorem tcp_reports_taken_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {now : U64} {ts ts' : TcpSocks} (taken : StackEffect.ReportsTaken tcp now ts ts') :
    ∀ {calls : List (TcpSettleCall × TcpSettleAnswer)} {es : Slice sockets.TcpEntry},
      tcpPullCalls tcp now ts = ok calls →
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
      ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
      (∀ c ∈ calls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∧
      ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
        es'.length = es.length ∧
        ∀ (j : Usize) (e : sockets.TcpEntry), es[j]? = some e →
          es'[j]? = some (tcpEntryAfterCalls j e calls) := by
  induction taken with
  | @last s b none_ =>
    intro calls es named read
    obtain ⟨pulled, host, pull, shape⟩ := StackEffect.tcpSockets_pull_one_iff.mp none_
    cases pulled with
    | Taken => obtain ⟨no, _⟩ := shape; cases no
    | Up notice => cases notice <;> (obtain ⟨no, _⟩ := shape; cases no)
    | Nothing =>
      obtain ⟨_, rfl⟩ := shape
      unfold tcpPullCalls at named
      simp only [pull, none_, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at named
      obtain rfl := Library.ok_inj named
      refine ⟨rfl, rfl, rfl, rfl, ?_, es, read, rfl, fun j e at_ => at_⟩
      intro c hc
      cases List.mem_singleton.mp hc
      exact ⟨.Nothing, rfl⟩
  | @more s mid b one rest ih =>
    intro calls es named read
    obtain ⟨pulled, host, pull, shape⟩ := StackEffect.tcpSockets_pull_one_iff.mp one
    unfold tcpPullCalls at named
    simp only [pull, one, Std.bind_ok, ↓reduceIte] at named
    obtain ⟨restCalls, restNamed, named⟩ := Library.bind_ok_inv named
    obtain rfl := Library.ok_inj named
    have onlyPull : (∀ c ∈ restCalls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) →
        ∀ c ∈ (.inr (.inr ()), .inr (.inr pulled)) :: restCalls, ∃ p, c = (.inr (.inr ()), .inr (.inr p)) := by
      intro tail c hc
      rcases List.mem_cons.mp hc with rfl | mem
      · exact ⟨pulled, rfl⟩
      · exact tail c mem
    cases pulled with
    | Nothing => obtain ⟨no, _⟩ := shape; cases no
    | Taken =>
      obtain ⟨_, rfl⟩ := shape
      obtain ⟨hS, hC, hN, hE, hP, es', hRef', hLen', hAt'⟩ := ih restNamed read
      exact ⟨hS, hC, hN, hE, onlyPull hP, es', hRef', hLen', hAt'⟩
    | Up notice =>
      cases notice with
      | Readable _ | Refused _ =>
        obtain ⟨_, rfl⟩ := shape
        obtain ⟨hS, hC, hN, hE, hP, es', hRef', hLen', hAt'⟩ := ih restNamed read
        exact ⟨hS, hC, hN, hE, onlyPull hP, es', hRef', hLen', hAt'⟩
      | Report told =>
        obtain ⟨_, kept⟩ := shape
        obtain ⟨sl, back, lent, rfl⟩ := StackEffect.tcpSockets_keep_report_iff.mp kept
        obtain ⟨sl0, back0, hRef0, hMut0, hBack0⟩ := entriesLaw s.entries
        obtain rfl := Library.ok_inj (read.symm.trans hRef0)
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent.symm.trans hMut0)
        let sl1 := sl.set_opt told.name.row (sl[told.name.row]?.map fun e => StackEffect.entryReported e told.name told.report)
        have hLen1 : sl1.length = sl.length := by simp [sl1, Slice.length, List.length_set_opt]
        have hRef1 : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref (back sl1) = ok sl1 := hBack0 sl1 hLen1
        obtain ⟨hS, hC, hN, hE, hP, es', hRef', hLen', hAt'⟩ := ih restNamed hRef1
        refine ⟨hS, hC, hN, hE, onlyPull hP, es', hRef', hLen'.trans hLen1, fun j e at_ => ?_⟩
        have hStep : sl1[j]? = some (if told.name.row = j then StackEffect.entryReported e told.name told.report else e) := by
          dsimp only [sl1]
          cases hRow : sl[told.name.row]? with
          | none =>
            have ne : told.name.row ≠ j := by rintro rfl; rw [hRow] at at_; cases at_
            rw [Option.map_none, ite_eq_right ne]
            change (sl.set_opt told.name.row none).val[j.val]? = some e
            rw [Slice.set_opt_val_eq, list_set_opt_none']
            exact at_
          | some eRow =>
            rw [Option.map_some]
            have hBound : told.name.row.val < sl.val.length := (List.getElem?_eq_some_iff.mp hRow).1
            by_cases same : told.name.row = j
            · subst same
              cases Option.some.inj (hRow.symm.trans at_)
              rw [ite_eq_left rfl]
              change (sl.set_opt told.name.row (some _)).val[told.name.row.val]? = some _
              rw [Slice.set_opt_val_eq, list_set_opt_some', List.getElem?_set_self hBound]
            · rw [ite_eq_right same]
              have neVal : told.name.row.val ≠ j.val := fun eq => same (UScalar.eq_of_val_eq eq)
              change (sl.set_opt told.name.row (some _)).val[j.val]? = some e
              rw [Slice.set_opt_val_eq, list_set_opt_some', List.getElem?_set_ne neVal]
              exact at_
        exact hAt' j _ hStep

/-- `pull_reports` keeps the table's metadata and updates each entry by the reports pulled in
`tcpPullCalls`. -/
theorem tcp_pull_reports_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {now : U64} {pulled : Bool}
    {calls : List (TcpSettleCall × TcpSettleAnswer)} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp.TcpSockets.pull_reports tcp ts now = ok (pulled, ts'))
    (named : tcpPullCalls tcp now ts = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    (∀ c ∈ calls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∧
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      ∀ (j : Usize) (e : sockets.TcpEntry), es[j]? = some e →
        es'[j]? = some (tcpEntryAfterCalls j e calls) :=
  tcp_reports_taken_entries entriesLaw (StackEffect.tcpSockets_pull_reports_taken run) named read

#print axioms tcp_pull_reports_calls
#print axioms tcp_pull_reports_entries

/-- The same at any time `now`, not only the clock of the table: the calls alone. -/
theorem tcp_pull_reports_host_ran {ts ts' : TcpSocks} {now : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp ts now = ok (pulled, ts')) :
    ∃ calls, TcpHostRan TcpMem laws mtu opens timed now (tcpAtMtu ts.host mtu) calls (tcpAtMtu ts'.host mtu) :=
  let ⟨calls, _, ran, _⟩ := tcp_reports_taken_calls (StackEffect.tcpSockets_pull_reports_taken run)
  ⟨calls, ran⟩

private theorem TcpPullSteps.keeps_mtu {now : U64} {host last : Tcp TM B G C O} {reports}
    (steps : TcpPullSteps TcpMem now host reports last) : last.device_mtu = host.device_mtu := by
  induction steps with
  | nil _ => rfl
  | cons pull _ ih => exact ih.trans ((tcp_pull_ignores_mtu (mem := TcpMem) now).keeps pull)

theorem tcp_pull_reports_keeps_mtu (law : RowsLawful TcpRows)
    {ts ts' : TcpSocks} {now : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp ts now = ok (pulled, ts')) :
    ts'.host.device_mtu = ts.host.device_mtu := by
  obtain ⟨_, _, steps, _⟩ := tcp_pull_reports_rows law (Machines.Storage.RowsAgree.refl _ ts.host.rows) run
  exact steps.keeps_mtu

end StackGlue.Poll
