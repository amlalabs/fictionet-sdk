import StackProofs.Top.Glue.PollRowWritten
import StackProofs.Top.Glue.PollTcpAbortAtCall
import StackProofs.Top.Glue.PollTcpTableAfterCalls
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

/-- The reports kept on an entry do not show once it is opened. -/
theorem entryOpened_after_calls (slot : Usize) (generation : U64) (listen : sockets.ListenEndpoint)
    (e : sockets.TcpEntry) (calls : HostCalls) :
    StackEffect.entryOpened generation listen (tcpEntryAfterCalls slot e calls) =
      StackEffect.entryOpened generation listen e := by
  obtain ⟨state, tag, number, -, -, settings, -, epoch⟩ := tcpEntryAfterCalls_keeps slot e calls
  simp only [StackEffect.entryOpened, state, tag, number, settings, epoch]

/-- `finish_open`, after the calls `first` of the open, writes `opened`, `listen`, `icmp`, `abandoned` and `room` on
row `slot`, leaves every other row and the table's metadata as they were, and makes only `Set` calls on `nm`. -/
theorem tcp_finish_open_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts mid ts' : TcpSocks} {slot : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
    {listen : sockets.ListenEndpoint} {first post : HostCalls} {es es1 : Slice sockets.TcpEntry}
    (left : TcpTableAfter tcp ts es first mid es1)
    (run : sockets.tcp.TcpSockets.finish_open tcp mid slot nm listen = ok ts')
    (named : tcpFinishOpenCalls tcp mid slot nm listen = ok post) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    (∀ c ∈ post, ∃ s ans, c = (.inl (.Set nm s, tcpNoOctets), .inl (ans, []))) ∧
    (∀ e, es[slot]? = some e → ∃ tsPre,
      tcpGiveChangedCalls tcp tsPre nm sockets.tcp.Settings.OPENED e.settings = ok post) ∧
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[slot]? = some e → es'[slot]? = some (StackEffect.entryOpened nm.generation listen e)) ∧
      (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ slot → es[j]? = some e₀ →
        es'[j]? = some (tcpEntryAfterCalls j e₀ (first ++ post))) := by
  obtain ⟨_, _, _, held, lent, given⟩ := StackEffect.tcpSockets_finish_open_ran run
  rw [tcpFinishOpenCalls_eq held lent] at named
  obtain ⟨entries, set, count, now, epoch, sets⟩ := tcp_give_changed_entries given named
  obtain ⟨es', read, length, wrote, others⟩ :=
    row_written entriesLaw left.read lent slot (StackEffect.entryOpened nm.generation listen)
  refine ⟨set.trans left.set, count.trans left.count, now.trans left.now, epoch.trans left.epoch, sets,
    fun e here => ?_, es', by rw [entries]; exact read, length.trans left.length, fun e here => ?_,
    fun j e other here => ?_⟩
  · simp only [sockets.tcp.TcpSockets.settings_at, left.read, core.slice.Slice.get, Std.bind_ok,
      left.entry slot e here, (tcpEntryAfterCalls_keeps slot e _).2.2.2.2.2.1] at held
    cases Library.ok_inj held
    exact ⟨_, named⟩
  · rw [wrote _ (left.entry slot e here), entryOpened_after_calls]
  · rw [tcpEntryAfterCalls_append, tcpEntryAfterCalls_of_no_reports j _ fun c mem _ is => by
      obtain ⟨_, _, set⟩ := sets c mem
      cases (congrArg Prod.snd set).symm.trans is]
    exact (others j other).trans (left.entry j e here)

/-- `abort_before_open` leaves the entries and table metadata unchanged, and makes an ABORT of the row. -/
theorem tcp_abort_before_open_entries {ts ts' : TcpSocks} {slot : Usize} {calls : HostCalls}
    {es : Slice sockets.TcpEntry} {asks : fictionet_interface_streams.tcp.TcpHostCall → Prop} {aborts : Prop}
    (may : aborts)
    (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp ts slot = ok ts')
    (named : tcpAbortBeforeOpenCalls tcp ts slot = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    TcpTableAfter tcp ts es calls ts' es ∧ ∀ c ∈ calls, TcpUnopened asks slot aborts c := by
  obtain ⟨_, _, -, rfl⟩ := StackEffect.tcpSockets_abort_before_open_ran run
  obtain ⟨_, asked, named⟩ := Library.bind_ok_inv named
  obtain rfl := Library.ok_inj named
  obtain ⟨number, ans, rfl, answered⟩ := tcpAbortAtCall_answered asked
  exact ⟨by split <;> exact .of_same read (List.forall_mem_singleton.mpr ⟨_, rfl⟩),
    List.forall_mem_singleton.mpr (.abort may number answered)⟩

section

variable {call : fictionet_interface_streams.tcp.TcpHostCall} {slot : Usize}
  (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
  (answers : ∀ {host host' : Tcp TM B G C O} {now said},
    Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst host now call = ok (said, host') →
    (∃ generation, said = .Named { row := slot, generation }) ∨ ∃ e, said = .Refused e)
  {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {result : OpenAnswer} {calls : HostCalls}
  {es : Slice sockets.TcpEntry}
include entriesLaw answers

/-- What `open_refused` leaves, where the host answers `call` as an OPEN of the row `slot`. -/
theorem tcp_open_refused_entries {error : fictionet_interface_streams.tcp.TcpError}
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp ts call error = ok (result, ts'))
    (named : tcpOpenRefusedCalls tcp ts call error = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ∃ es', TcpTableAfter tcp ts es calls ts' es' ∧ TcpOpenCalls (· = call) slot False calls result := by
  rcases StackEffect.tcpSockets_open_refused_ran run with ⟨other, rfl, rfl⟩ | ⟨rfl, _, mid, pulled, rest⟩
  · obtain rfl : [] = calls := by cases error <;> first | exact absurd rfl other | exact Library.ok_inj named
    exact ⟨es, .refl read, List.forall_mem_nil _⟩
  obtain ⟨pulls, pullNamed, named⟩ := Library.bind_ok_inv named
  rw [pulled, Std.bind_ok] at named
  obtain ⟨set, count, now, epoch, took, es1, read1, length, entry⟩ :=
    tcp_pull_reports_entries entriesLaw pulled pullNamed read
  have left : TcpTableAfter tcp ts es pulls mid es1 := ⟨set, count, now, epoch, read1, length, entry⟩
  have took : ∀ c ∈ pulls, TcpUnopened (· = call) slot False c := fun c mem => by
    obtain ⟨_, rfl⟩ := took c mem
    exact .pull _
  rcases rest with ⟨rfl, rfl, rfl⟩ | ⟨rfl, said, host, called, rfl, rfl⟩
  · obtain rfl := Library.ok_inj named
    exact ⟨es1, left, took⟩
  · simp only [↓reduceIte, called, Std.bind_ok] at named
    obtain rfl := Library.ok_inj named
    exact ⟨es1, left.trans (.of_same read1 (List.forall_mem_singleton.mpr ⟨_, rfl⟩)),
      .after took (.of_answer rfl (answers called))⟩

/-- What an open that asks `call` leaves, where the host answers it as an OPEN of the row `slot`. -/
theorem tcp_ask_open_entries (ran : StackEffect.OpenAsked tcp ts call result ts')
    (named : tcpAskOpenCalls tcp ts call = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ∃ es', TcpTableAfter tcp ts es calls ts' es' ∧ TcpOpenCalls (· = call) slot False calls result := by
  obtain ⟨said, host, called, rest⟩ := ran
  have left : TcpTableAfter tcp ts es [(.inl (call, tcpNoOctets), .inl (said, []))] { ts with host } es :=
    .of_same read (List.forall_mem_singleton.mpr ⟨_, rfl⟩)
  have first := TcpOpenCalls.of_answer (asks := (· = call)) (aborts := False) rfl (answers called)
  unfold tcpAskOpenCalls at named
  rw [called, Std.bind_ok] at named
  rcases rest with ⟨e, rfl, refused⟩ | ⟨other, rfl, rfl⟩
  · obtain ⟨_, restNamed, named⟩ := Library.bind_ok_inv named
    obtain rfl := Library.ok_inj named
    obtain ⟨es', more, made⟩ := tcp_open_refused_entries entriesLaw answers refused restNamed read
    exact ⟨es', left.trans more, .after first made⟩
  · cases said with
    | Refused e => exact absurd rfl (other e)
    | _ => cases Library.ok_inj named; exact ⟨es, left, first⟩

end

/-- What `listen_after_time_wait` leaves. -/
theorem tcp_listen_after_time_wait_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {result : core.result.Result fictionet_interface_streams.tcp.TcpName sockets.tcp.ListenError}
    {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp ts at_ port bound = ok (result, ts'))
    (named : tcpListenAfterTimeWaitCalls tcp ts at_ port bound = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ∃ es', TcpTableAfter tcp ts es calls ts' es' ∧
      TcpOpenCalls (· = .OpenPassive at_ port bound) at_
        (stream.Tcp.row_state tcp.fictionet_layer_tcpmemoryMemoryInst ts.host at_ = ok (some .TimeWait))
        calls result := by
  obtain ⟨state, state_, rest⟩ := StackEffect.tcpSockets_listen_after_time_wait_ran run
  unfold tcpListenAfterTimeWaitCalls at named
  rw [state_, Std.bind_ok] at named
  rcases rest with ⟨other, rfl, rfl⟩ | ⟨rfl, _, opened, aborted, open_, rfl⟩
  · obtain rfl : [] = calls := by
      split at named
      · exact absurd rfl other
      · exact Library.ok_inj named
    exact ⟨es, .refl read, List.forall_mem_nil _⟩
  obtain ⟨_, firstNamed, named⟩ := Library.bind_ok_inv named
  rw [aborted, Std.bind_ok] at named
  obtain ⟨_, restNamed, named⟩ := Library.bind_ok_inv named
  obtain rfl := Library.ok_inj named
  obtain ⟨left, before⟩ := tcp_abort_before_open_entries state_ aborted firstNamed read
  obtain ⟨es', more, made⟩ := tcp_ask_open_entries entriesLaw TcpTop.host_call_open_passive_answer
    (StackEffect.tcpSockets_open_passive_ran open_) restNamed left.read
  exact ⟨es', left.trans more, .after before (by cases opened <;> exact made.mono (fun _ => id) False.elim)⟩

/-- A `listen` that is taken up to its `finish_open`. -/
private theorem tcp_listen_opening
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {endpoint : sockets.ListenEndpoint}
    {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (.Ok (), ts'))
    (named : tcpListenCalls tcp ts h endpoint = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ∃ slot nm bound mid es1 first post,
      sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) ∧ endpoint.port ≠ 0#u16 ∧
      sockets.tcp.bound_of endpoint.address = ok bound ∧ TcpTableAfter tcp ts es first mid es1 ∧
      TcpOpenCalls (· = .OpenPassive slot endpoint.port bound) slot True first (.Ok nm : OpenAnswer) ∧
      calls = first ++ post ∧ sockets.tcp.TcpSockets.finish_open tcp mid slot nm endpoint = ok ts' ∧
      tcpFinishOpenCalls tcp mid slot nm endpoint = ok post := by
  obtain ⟨slot, bound, opened, one, row, port, bound_, open_, rest⟩ := StackEffect.tcpSockets_listen_taken run
  simp only [tcpListenCalls, row, Std.bind_ok, ite_eq_right port, bound_] at named
  obtain ⟨first, firstNamed, named⟩ := Library.bind_ok_inv named
  rw [open_, Std.bind_ok] at named
  obtain ⟨es1, left, made⟩ := tcp_ask_open_entries entriesLaw TcpTop.host_call_open_passive_answer
    (StackEffect.tcpSockets_open_passive_ran open_) firstNamed read
  rcases rest with ⟨nm, rfl, finished⟩ | ⟨_, nm, two, rfl, waited, finished⟩
  · obtain ⟨post, postNamed, named⟩ := Library.bind_ok_inv named
    exact ⟨slot, nm, bound, one, es1, first, post, row, port, bound_, left, made.mono (fun _ => id) False.elim,
      (Library.ok_inj named).symm, finished,
      postNamed⟩
  · obtain ⟨second, secondNamed, named⟩ := Library.bind_ok_inv named
    simp only [waited, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at named
    obtain ⟨post, postNamed, named⟩ := Library.bind_ok_inv named
    obtain ⟨es2, more, last⟩ := tcp_listen_after_time_wait_entries entriesLaw waited secondNamed left.read
    exact ⟨slot, nm, bound, two, es2, first ++ second, post, row, port, bound_, left.trans more,
      .after (made.mono (fun _ => id) False.elim) (last.mono (fun _ => id) fun _ => trivial),
      (Library.ok_inj named).symm, finished, postNamed⟩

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
          opened := some nm.generation, listen := endpoint, icmp := none, abandoned := 0#u64, room := 0#usize,
          shown := 0#usize }) ∧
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
  obtain ⟨slot, nm, bound, _, _, _, post, row, port, bound_, left, made, rfl, finished, postNamed⟩ :=
    tcp_listen_opening entriesLaw run named read
  obtain ⟨set, count, now, epoch, sets, given, es', read', length, wrote, others⟩ :=
    tcp_finish_open_entries entriesLaw left finished postNamed
  obtain ⟨here, _, pre, rfl, rfl, before⟩ := made
  exact ⟨set, count, now, epoch, slot, nm, bound, es', pre, post, row, here, port, bound_, read', length, wrote, others,
    rfl, fun c mem => (tcpUnopened_iff.mp (before c mem)).imp_right (.imp_left fun ⟨_, e, rfl, is⟩ => ⟨e, is⟩),
    sets, given⟩

end StackGlue.Poll
