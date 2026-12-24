import StackProofs.Top.Glue.PollRowWritten
import StackProofs.Top.Glue.PollTcpAbortAtCall
import StackProofs.Top.Glue.PollTcpTableRanOpen

/-! # What `listen` and the pieces of every open leave in the entries of the table -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "OpenAnswer" => core.result.Result fictionet_interface_streams.tcp.TcpName
  fictionet_interface_streams.tcp.TcpError
local notation "HostCalls" => List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)

/-- `finish_open` writes `opened`, `listen`, `icmp`, `abandoned` and `room` on row `at_`, leaves
every other row and the table's metadata as they were, and makes only `Set` calls on `nm`. -/
theorem tcp_finish_open_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
    {listen : sockets.ListenEndpoint} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp.TcpSockets.finish_open tcp ts at_ nm listen = ok ts')
    (named : tcpFinishOpenCalls tcp ts at_ nm listen = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    (∀ c ∈ calls, ∃ s ans, c = (.inl (.Set nm s, tcpNoOctets), .inl (ans, []))) ∧
    (∀ e, es[at_]? = some e → ∃ tsPre,
      tcpGiveChangedCalls tcp tsPre nm sockets.tcp.Settings.OPENED e.settings = ok calls) ∧
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[at_]? = some e →
        es'[at_]? = some { e with
          opened := some nm.generation, listen := listen, icmp := none, abandoned := 0#u64, room := 0#usize }) ∧
      (∀ j, j ≠ at_ → es'[j]? = es[j]?) := by
  obtain ⟨_, _, _, held, lent, given⟩ := StackEffect.tcpSockets_finish_open_ran run
  rw [tcpFinishOpenCalls_eq held lent] at named
  obtain ⟨hE, hS, hC, hN, hEp, hSets⟩ := tcp_give_changed_entries given named
  obtain ⟨es', hRef, hLen, hAt, hOther⟩ :=
    row_written entriesLaw read lent at_ (StackEffect.entryOpened nm.generation listen)
  refine ⟨hS, hC, hN, hEp, hSets, fun e here => ?_, es', by rw [hE]; exact hRef, hLen, hAt, hOther⟩
  simp only [sockets.tcp.TcpSockets.settings_at, read, core.slice.Slice.get, Std.bind_ok, here] at held
  cases Library.ok_inj held
  exact ⟨_, named⟩

/-- `abort_before_open` leaves the entries and table metadata unchanged, and makes one `Abort` call
whose answer is either `Taken` or `Refused`. -/
theorem tcp_abort_before_open_entries {ts ts' : TcpSocks} {at_ : Usize} {calls : HostCalls}
    (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_ = ok ts')
    (named : tcpAbortBeforeOpenCalls tcp ts at_ = ok calls) :
    ts'.entries = ts.entries ∧ ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
      ∃ number ans, calls = [(.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, []))] ∧
        (ans = .Taken ∨ ∃ e, ans = .Refused e) := by
  obtain ⟨_, _, -, rfl⟩ := StackEffect.tcpSockets_abort_before_open_ran run
  unfold tcpAbortBeforeOpenCalls at named
  obtain ⟨_, asked, named⟩ := Library.bind_ok_inv named
  obtain rfl := Library.ok_inj named
  obtain ⟨number, ans, rfl, answered⟩ := tcpAbortAtCall_answered asked
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, number, ans, rfl, answered⟩

/-- `open_refused` keeps the table metadata, updates each entry by the reports pulled in
`tcpOpenRefusedCalls`, and on `Ok nm` ends with the `Named nm` answer to `call`. -/
theorem tcp_open_refused_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {call : fictionet_interface_streams.tcp.TcpHostCall}
    {error : fictionet_interface_streams.tcp.TcpError} {result : OpenAnswer}
    {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp ts call error = ok (result, ts'))
    (named : tcpOpenRefusedCalls tcp ts call error = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    (∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      ∀ (j : Usize) (e : sockets.TcpEntry), es[j]? = some e →
        es'[j]? = some (tcpEntryAfterCalls j e calls)) ∧
    match result with
    | .Ok nm =>
      ∃ pulls s0 s1,
        Tcp.host_call TcpMem s0 ts.now call = ok (.Named nm, s1) ∧
        calls = pulls ++ [(.inl (call, tcpNoOctets), .inl (.Named nm, []))] ∧
        ∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))
    | .Err _ =>
      ∀ c ∈ calls, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
        (∃ ans s0 s1, Tcp.host_call TcpMem s0 ts.now call = ok (ans, s1) ∧
          (∀ who, ans ≠ .Named who) ∧ c = (.inl (call, tcpNoOctets), .inl (ans, []))) := by
  rcases StackEffect.tcpSockets_open_refused_ran run with ⟨other, rfl, rfl⟩ | ⟨rfl, _, mid, pulled, rest⟩
  · obtain rfl : [] = calls := by cases error <;> first | exact absurd rfl other | exact Library.ok_inj named
    exact ⟨rfl, rfl, rfl, rfl, ⟨es, read, rfl, fun _ _ here => here⟩, List.forall_mem_nil _⟩
  unfold tcpOpenRefusedCalls at named
  obtain ⟨pulls, pullNamed, named⟩ := Library.bind_ok_inv named
  rw [pulled, Std.bind_ok] at named
  obtain ⟨hS, hC, hN, hEp, hPulls, es1, hRef, hLen, hAt⟩ := tcp_pull_reports_entries entriesLaw pulled pullNamed read
  rcases rest with ⟨rfl, rfl, rfl⟩ | ⟨rfl, said, host, called, rfl, rfl⟩
  · obtain rfl := Library.ok_inj named
    exact ⟨hS, hC, hN, hEp, ⟨es1, hRef, hLen, hAt⟩, fun c mem => .inl (hPulls c mem)⟩
  · simp only [↓reduceIte, called, Std.bind_ok] at named
    obtain rfl := Library.ok_inj named
    rw [hN] at called
    refine ⟨hS, hC, hN, hEp, ⟨es1, hRef, hLen, fun j e here => ?_⟩, ?_⟩
    · rw [tcpEntryAfterCalls_append]
      exact hAt j e here
    · cases said with
      | Named nm => exact ⟨pulls, mid.host, host, called, rfl, hPulls⟩
      | _ =>
        exact List.forall_mem_append.mpr ⟨fun c mem => .inl (hPulls c mem),
          List.forall_mem_singleton.mpr (.inr ⟨_, mid.host, host, called, (fun _ is => nomatch is), rfl⟩)⟩

/-- `open_passive` keeps the table metadata, updates each entry by the reports pulled in
`tcpOpenPassiveCalls`, and on `Ok nm` ends with the `Named nm` answer to `OpenPassive` on row `at_`. -/
theorem tcp_open_passive_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {result : OpenAnswer} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts at_ port bound = ok (result, ts'))
    (named : tcpOpenPassiveCalls tcp ts at_ port bound = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    (∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      ∀ (j : Usize) (e : sockets.TcpEntry), es[j]? = some e →
        es'[j]? = some (tcpEntryAfterCalls j e calls)) ∧
    match result with
    | .Ok nm =>
      nm.row = at_ ∧
      ∃ pre, calls = pre ++ [(.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Named nm, []))] ∧
        ∀ c ∈ pre, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
          (∃ e, c = (.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Refused e, [])))
    | .Err _ =>
      ∀ c ∈ calls, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
        (∃ e, c = (.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Refused e, []))) := by
  obtain ⟨said, host, called, rest⟩ := StackEffect.tcpSockets_open_passive_ran run
  unfold tcpOpenPassiveCalls at named
  rw [called, Std.bind_ok] at named
  rcases TcpTop.host_call_open_passive_answer called with ⟨_, rfl⟩ | ⟨e, rfl⟩
  · rcases rest with ⟨_, no, -⟩ | ⟨-, rfl, rfl⟩
    · cases no
    obtain rfl := Library.ok_inj named
    exact ⟨rfl, rfl, rfl, rfl, ⟨es, read, rfl, fun _ _ here => here⟩, rfl, [], rfl, List.forall_mem_nil _⟩
  rcases rest with ⟨_, is, refused⟩ | ⟨no, -⟩
  · cases is
    obtain ⟨_, restNamed, named⟩ := Library.bind_ok_inv named
    obtain rfl := Library.ok_inj named
    obtain ⟨hS, hC, hN, hEp, kept, made⟩ := tcp_open_refused_entries entriesLaw refused restNamed read
    refine ⟨hS, hC, hN, hEp, kept, ?_⟩
    cases result with
    | Ok nm =>
      obtain ⟨pulls, _, _, again, rfl, hPulls⟩ := made
      rcases TcpTop.host_call_open_passive_answer again with ⟨_, is⟩ | ⟨_, is⟩ <;> cases is
      exact ⟨rfl, _ :: pulls, rfl, List.forall_mem_cons.mpr ⟨.inr ⟨e, rfl⟩, fun c mem => .inl (hPulls c mem)⟩⟩
    | Err _ =>
      refine List.forall_mem_cons.mpr ⟨.inr ⟨e, rfl⟩, fun c mem => (made c mem).imp_right ?_⟩
      rintro ⟨_, _, _, again, other, rfl⟩
      rcases TcpTop.host_call_open_passive_answer again with ⟨_, rfl⟩ | ⟨e', rfl⟩
      · exact absurd rfl (other _)
      · exact ⟨e', rfl⟩
  · exact absurd rfl (no e)

/-- `listen_after_time_wait` keeps the table metadata, updates each entry by the reports pulled in
`tcpListenAfterTimeWaitCalls`, and on `Ok nm` ends with the `Named nm` answer to `OpenPassive` on
row `at_`. -/
theorem tcp_listen_after_time_wait_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {result : core.result.Result fictionet_interface_streams.tcp.TcpName sockets.tcp.ListenError}
    {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp ts at_ port bound = ok (result, ts'))
    (named : tcpListenAfterTimeWaitCalls tcp ts at_ port bound = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    (∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      ∀ (j : Usize) (e : sockets.TcpEntry), es[j]? = some e →
        es'[j]? = some (tcpEntryAfterCalls j e calls)) ∧
    match result with
    | .Ok nm =>
      nm.row = at_ ∧
      ∃ pre, calls = pre ++ [(.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Named nm, []))] ∧
        ∀ c ∈ pre, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
          (∃ e, c = (.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Refused e, []))) ∨
          (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
            c = (.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, [])))
    | .Err _ =>
      ∀ c ∈ calls, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
        (∃ e, c = (.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Refused e, []))) ∨
        (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
          c = (.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, []))) := by
  obtain ⟨state, state_, rest⟩ := StackEffect.tcpSockets_listen_after_time_wait_ran run
  unfold tcpListenAfterTimeWaitCalls at named
  rw [state_, Std.bind_ok] at named
  rcases rest with ⟨other, rfl, rfl⟩ | ⟨rfl, _, opened, aborted, open_, rfl⟩
  · obtain rfl : [] = calls := by
      split at named
      · exact absurd rfl other
      · exact Library.ok_inj named
    exact ⟨rfl, rfl, rfl, rfl, ⟨es, read, rfl, fun _ _ here => here⟩, List.forall_mem_nil _⟩
  obtain ⟨_, firstNamed, named⟩ := Library.bind_ok_inv named
  rw [aborted, Std.bind_ok] at named
  obtain ⟨_, restNamed, named⟩ := Library.bind_ok_inv named
  obtain rfl := Library.ok_inj named
  obtain ⟨hE1, hS1, hC1, hN1, hEp1, number, ans, rfl, answered⟩ := tcp_abort_before_open_entries aborted firstNamed
  obtain ⟨hS2, hC2, hN2, hEp2, kept, made⟩ :=
    tcp_open_passive_entries entriesLaw open_ restNamed (by rw [hE1]; exact read)
  refine ⟨hS2.trans hS1, hC2.trans hC1, hN2.trans hN1, hEp2.trans hEp1, kept, ?_⟩
  cases opened with
  | Ok nm =>
    obtain ⟨row, pre, rfl, before⟩ := made
    exact ⟨row, _ :: pre, rfl, List.forall_mem_cons.mpr
      ⟨.inr (.inr ⟨number, ans, answered, rfl⟩), fun c mem => (before c mem).imp_right .inl⟩⟩
  | Err _ =>
    exact List.forall_mem_cons.mpr
      ⟨.inr (.inr ⟨number, ans, answered, rfl⟩), fun c mem => (made c mem).imp_right .inl⟩

/-- The reports kept on an entry do not show once it is opened. -/
theorem entryOpened_after_calls (slot : Usize) (generation : U64) (listen : sockets.ListenEndpoint)
    (e : sockets.TcpEntry) (calls : HostCalls) :
    StackEffect.entryOpened generation listen (tcpEntryAfterCalls slot e calls) =
      StackEffect.entryOpened generation listen e := by
  obtain ⟨state, tag, number, -, -, settings, -, epoch⟩ := tcpEntryAfterCalls_keeps slot e calls
  simp only [StackEffect.entryOpened, state, tag, number, settings, epoch]

/-- A `listen` that is taken up to its `finish_open`: the calls before it end with the OPEN that named the
connection. -/
private theorem tcp_listen_opening
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {endpoint : sockets.ListenEndpoint}
    {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (.Ok (), ts'))
    (named : tcpListenCalls tcp ts h endpoint = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ∃ slot nm bound mid es1 pre post,
      sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) ∧ nm.row = slot ∧ endpoint.port ≠ 0#u16 ∧
      sockets.tcp.bound_of endpoint.address = ok bound ∧
      (mid.set = ts.set ∧ mid.count = ts.count ∧ mid.now = ts.now ∧ mid.epoch = ts.epoch) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref mid.entries = ok es1 ∧ es1.length = es.length ∧
      (∀ (j : Usize) (e : sockets.TcpEntry), es[j]? = some e → es1[j]? = some (tcpEntryAfterCalls j e
        (pre ++ [(.inl (.OpenPassive slot endpoint.port bound, tcpNoOctets), .inl (.Named nm, []))]))) ∧
      calls = pre ++ [(.inl (.OpenPassive slot endpoint.port bound, tcpNoOctets), .inl (.Named nm, []))] ++ post ∧
      (∀ c ∈ pre, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
        (∃ e, c = (.inl (.OpenPassive slot endpoint.port bound, tcpNoOctets), .inl (.Refused e, []))) ∨
        (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
          c = (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])))) ∧
      sockets.tcp.TcpSockets.finish_open tcp mid slot nm endpoint = ok ts' ∧
      tcpFinishOpenCalls tcp mid slot nm endpoint = ok post := by
  obtain ⟨slot, bound, opened, one, row, port, bound_, open_, rest⟩ := StackEffect.tcpSockets_listen_taken run
  simp only [tcpListenCalls, row, Std.bind_ok, ite_eq_right port, bound_] at named
  obtain ⟨first, firstNamed, named⟩ := Library.bind_ok_inv named
  rw [open_, Std.bind_ok] at named
  obtain ⟨hS1, hC1, hN1, hEp1, ⟨es1, hRef1, hLen1, hAt1⟩, made⟩ :=
    tcp_open_passive_entries entriesLaw open_ firstNamed read
  rcases rest with ⟨nm, rfl, finished⟩ | ⟨_, nm, two, rfl, waited, finished⟩
  · obtain ⟨post, postNamed, named⟩ := Library.bind_ok_inv named
    obtain rfl := Library.ok_inj named
    obtain ⟨here, pre, rfl, before⟩ := made
    exact ⟨slot, nm, bound, one, es1, pre, post, row, here, port, bound_, ⟨hS1, hC1, hN1, hEp1⟩, hRef1, hLen1, hAt1,
      rfl, fun c mem => (before c mem).imp_right .inl, finished, postNamed⟩
  · obtain ⟨second, secondNamed, named⟩ := Library.bind_ok_inv named
    simp only [waited, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at named
    obtain ⟨post, postNamed, named⟩ := Library.bind_ok_inv named
    obtain rfl := Library.ok_inj named
    obtain ⟨hS2, hC2, hN2, hEp2, ⟨es2, hRef2, hLen2, hAt2⟩, here, pre, rfl, before⟩ :=
      tcp_listen_after_time_wait_entries entriesLaw waited secondNamed hRef1
    refine ⟨slot, nm, bound, two, es2, first ++ pre, post, row, here, port, bound_,
      ⟨hS2.trans hS1, hC2.trans hC1, hN2.trans hN1, hEp2.trans hEp1⟩, hRef2, hLen2.trans hLen1, fun j e here => ?_,
      by simp only [List.append_assoc], List.forall_mem_append.mpr ⟨fun c mem => (made c mem).imp_right .inl, before⟩,
      finished, postNamed⟩
    rw [List.append_assoc, tcpEntryAfterCalls_append]
    exact hAt2 j _ (hAt1 j e here)

/-- What `listen` leaves in the table when it answers `Ok ()`: at the handle's row, the entry has
`opened := some nm.generation`, `listen := endpoint`, `icmp := none`, `abandoned := 0`, `room := 0`,
and every other row has any reports pulled in `tcpListenCalls` applied to it (leaving it as it was
when no report was pulled for it). The connection `nm` is on the handle's row and is the one
`OpenPassive` named in `calls`, followed only by `Set` calls on `nm` from `give_changed`. -/
theorem public_tcp_listen_ok_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {endpoint : sockets.ListenEndpoint}
    {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (.Ok (), ts'))
    (named : tcpListenCalls tcp ts h endpoint = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ slot nm bound es' pre post,
      sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) ∧
      nm.row = slot ∧
      endpoint.port ≠ 0#u16 ∧
      sockets.tcp.bound_of endpoint.address = ok bound ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[slot]? = some e →
        es'[slot]? = some { e with
          opened := some nm.generation, listen := endpoint, icmp := none, abandoned := 0#u64, room := 0#usize }) ∧
      (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ slot → es[j]? = some e₀ →
        es'[j]? = some (tcpEntryAfterCalls j e₀ calls)) ∧
      calls = pre ++ [(.inl (.OpenPassive slot endpoint.port bound, tcpNoOctets), .inl (.Named nm, []))] ++ post ∧
      (∀ c ∈ pre, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
        (∃ e, c = (.inl (.OpenPassive slot endpoint.port bound, tcpNoOctets), .inl (.Refused e, []))) ∨
        (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
          c = (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])))) ∧
      (∀ c ∈ post, ∃ s ans, c = (.inl (.Set nm s, tcpNoOctets), .inl (ans, []))) ∧
      (∀ e, es[slot]? = some e → ∃ tsPre,
        tcpGiveChangedCalls tcp tsPre nm sockets.tcp.Settings.OPENED e.settings = ok post) := by
  obtain ⟨slot, nm, bound, mid, es1, pre, post, row, here, port, bound_, ⟨hS1, hC1, hN1, hEp1⟩, hRef1, hLen1, hAt1, rfl,
    before, finished, postNamed⟩ := tcp_listen_opening entriesLaw run named read
  obtain ⟨hS2, hC2, hN2, hEp2, sets, given, es', hRef2, hLen2, hAt2, hOther2⟩ :=
    tcp_finish_open_entries entriesLaw finished postNamed hRef1
  refine ⟨hS2.trans hS1, hC2.trans hC1, hN2.trans hN1, hEp2.trans hEp1, slot, nm, bound, es', pre, post, row, here,
    port, bound_, hRef2, hLen2.trans hLen1, fun e at_ => ?_, fun j e other at_ => ?_, rfl, before,
    sets, fun e at_ => ?_⟩
  · exact (hAt2 _ (hAt1 slot e at_)).trans (congrArg some (entryOpened_after_calls slot nm.generation endpoint e _))
  · rw [tcpEntryAfterCalls_append, tcpEntryAfterCalls_of_no_reports j _ fun c mem _ is => by
      obtain ⟨_, _, set⟩ := sets c mem
      cases set.symm.trans is]
    exact (hOther2 j other).trans (hAt1 j e at_)
  · obtain ⟨before', asked⟩ := given _ (hAt1 slot e at_)
    rw [(tcpEntryAfterCalls_keeps slot e _).2.2.2.2.2.1] at asked
    exact ⟨before', asked⟩

end StackGlue.Poll
