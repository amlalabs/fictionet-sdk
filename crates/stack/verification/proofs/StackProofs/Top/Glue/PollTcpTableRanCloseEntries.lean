import StackProofs.Top.Glue.PollRowWritten
import StackProofs.Top.Glue.PollTcpAbortAtCall
import StackProofs.Top.Glue.PollTcpTableRanClose

/-! # What `abort`, `remove_tcp` and `release_tcp` leave in the entries of the table -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

open StackEffect (settleSizes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "HostCalls" => List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)

/-- `drop_room` zeroes `room` on row `at_` and leaves every other row and the table metadata as they were. -/
theorem tcp_drop_room_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.drop_room tcp ts at_ = ok ts')
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[at_]? = some e → es'[at_]? = some { e with room := 0#usize }) ∧
      (∀ j, j ≠ at_ → es'[j]? = es[j]?) := by
  obtain ⟨_, _, lent, rfl⟩ := StackEffect.tcpSockets_drop_room_iff.mp run
  exact ⟨rfl, rfl, rfl, rfl, row_written entriesLaw read lent at_ _⟩

/-- What `abort` leaves in the table when it answers `Ok ()`: at the handle's row `room := 0`, every
other row and the table metadata are as they were, and `tcpAbortCalls` is a single `Abort` call. -/
theorem public_tcp_abort_ok_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.abort tcp ts h = ok (.Ok (), ts'))
    (named : tcpAbortCalls tcp ts h = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ slot es' number ans,
      sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[slot]? = some e → es'[slot]? = some { e with room := 0#usize }) ∧
      (∀ j, j ≠ slot → es'[j]? = es[j]?) ∧
      calls = [(.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, []))] ∧
      (ans = .Taken ∨ ∃ e, ans = .Refused e) := by
  rcases StackEffect.tcpSockets_abort_iff.mp run with ⟨-, no, -⟩ | ⟨slot, dropped, _, _, row, drop, -, -, rfl⟩
  · cases no
  simp only [tcpAbortCalls, row, core.result.Result.Insts.CoreOpsTry.branch, drop, Std.bind_ok] at named
  obtain ⟨_, asked, named⟩ := Library.bind_ok_inv named
  obtain rfl := Library.ok_inj named
  obtain ⟨number, ans, rfl, answered⟩ := tcpAbortAtCall_answered asked
  obtain ⟨hS, hC, hN, hEp, es', kept⟩ := tcp_drop_room_entries entriesLaw drop read
  split <;>
    exact ⟨hS, hC, hN, hEp, slot, es', number, ans, row, kept.1, kept.2.1, kept.2.2.1, kept.2.2.2, rfl, answered⟩

/-- `leave` marks row `at_` as `Leaving` with tag 0, `opened := none` and `room := 0`, and leaves
every other row and `set`, `now`, `epoch` unchanged. -/
theorem tcp_leave_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp.TcpSockets.leave tcp ts at_ = ok ts')
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[at_]? = some e → es'[at_]? = some (StackEffect.entryLeft e)) ∧
      (∀ j, j ≠ at_ → es'[j]? = es[j]?) := by
  obtain ⟨_, _, lent, rfl⟩ := StackEffect.tcpSockets_leave_iff.mp run
  exact ⟨rfl, rfl, rfl, row_written entriesLaw read lent at_ _⟩

/-- `free_if_settled` updates every row by the reports pulled in `tcpFreeIfSettledCalls`, and when
`settle` answers `true`, sets `state := .Free` on row `at_`. -/
theorem tcp_free_if_settled_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp.TcpSockets.free_if_settled tcp ts at_ = ok ts')
    (named : tcpFreeIfSettledCalls tcp ts at_ = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ es' pulls atOpen settled,
      calls = pulls ++ [(.inr (.inl (at_, settleSizes atOpen)), .inr (.inl settled))] ∧
      (∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[at_]? = some e →
        es'[at_]? = some (let e1 := tcpEntryAfterCalls at_ e calls
          if settled then { e1 with state := .Free } else e1)) ∧
      (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ at_ → es[j]? = some e₀ →
        es'[j]? = some (tcpEntryAfterCalls j e₀ calls)) := by
  obtain ⟨_, _, settled, _, pulled, settle, freed⟩ := StackEffect.tcpSockets_free_if_settled_iff.mp run
  have settle := StackEffect.tcpSockets_settle_iff.mpr ⟨_, settle, rfl⟩
  unfold tcpFreeIfSettledCalls at named
  obtain ⟨pulls, pullNamed, named⟩ := Library.bind_ok_inv named
  rw [pulled, Std.bind_ok] at named
  obtain ⟨_, _, named⟩ := Library.bind_ok_inv named
  rw [settle, Std.bind_ok] at named
  obtain rfl := Library.ok_inj named
  obtain ⟨hS, hC, hN, hEp, hPulls, es1, hRef1, hLen1, hAt1⟩ :=
    tcp_pull_reports_entries entriesLaw pulled pullNamed read
  have pullsAlone (j e sizes) : tcpEntryAfterCalls j e (pulls ++ [(.inr (.inl (at_, sizes)), .inr (.inl settled))]) =
      tcpEntryAfterCalls j e pulls := tcpEntryAfterCalls_append ..
  simp only [pullsAlone]
  rcases freed with ⟨rfl, rfl⟩ | ⟨rfl, _, _, lent, rfl⟩
  · exact ⟨hS, hC, hN, hEp, es1, pulls, _, false, rfl, hPulls, hRef1, hLen1, hAt1 at_, fun j e₀ _ => hAt1 j e₀⟩
  · obtain ⟨es2, hRef2, hLen2, hAt2, hOther2⟩ :=
      row_written entriesLaw hRef1 lent at_ fun e => { e with state := .Free }
    exact ⟨hS, hC, hN, hEp, es2, pulls, _, true, rfl, hPulls, hRef2, hLen2.trans hLen1,
      fun e here => hAt2 _ (hAt1 at_ e here), fun j e₀ other here => (hOther2 j other).trans (hAt1 j e₀ here)⟩

/-- `remove` clears row `at_` to `Leaving` or `Free` with tag 0, `opened := none`, `room := 0` and
generation kept, updates every other row by the reports pulled in `tcpRemoveCalls`, and its calls
are one `Abort` followed by pulls and one `settle`. -/
theorem tcp_remove_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp.TcpSockets.remove tcp ts at_ = ok ts')
    (named : tcpRemoveCalls tcp ts at_ = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ es' number ans pulls atOpen settled,
      calls = (.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, [])) ::
        (pulls ++ [(.inr (.inl (at_, settleSizes atOpen)), .inr (.inl settled))]) ∧
      (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
      (∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[at_]? = some e →
        ∃ e', es'[at_]? = some e' ∧ e'.tag = 0#u64 ∧ e'.opened = none ∧ e'.room = 0#usize ∧
          e'.generation = e.generation ∧ e'.state = (if settled then .Free else .Leaving)) ∧
      (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ at_ → es[j]? = some e₀ →
        es'[j]? = some (tcpEntryAfterCalls j e₀ calls)) := by
  obtain ⟨_, _, _, abort, leave, freed⟩ := StackEffect.tcpSockets_remove_iff.mp run
  unfold tcpRemoveCalls at named
  obtain ⟨_, asked, named⟩ := Library.bind_ok_inv named
  rw [abort, Std.bind_ok, leave, Std.bind_ok] at named
  obtain ⟨_, restNamed, named⟩ := Library.bind_ok_inv named
  obtain rfl := Library.ok_inj named
  obtain ⟨number, ans, rfl, answered⟩ := tcpAbortAtCall_answered asked
  obtain ⟨hS1, hN1, hEp1, es1, hRef1, hLen1, hAt1, hOther1⟩ := tcp_leave_entries entriesLaw leave read
  obtain ⟨hS2, _, hN2, hEp2, es2, pulls, atOpen, settled, rfl, hPulls, hRef2, hLen2, hAt2, hOther2⟩ :=
    tcp_free_if_settled_entries entriesLaw freed restNamed hRef1
  refine ⟨hS2.trans hS1, hN2.trans hN1, hEp2.trans hEp1, es2, number, ans, pulls, atOpen, settled, rfl, answered, hPulls, hRef2,
    hLen2.trans hLen1, fun e here => ⟨_, hAt2 _ (hAt1 e here), ?_⟩,
    fun j e₀ other here => hOther2 j e₀ other ((hOther1 j other).trans here)⟩
  obtain ⟨state, tag, generation, opened, -, -, room, -⟩ := tcpEntryAfterCalls_keeps at_ (StackEffect.entryLeft e)
    (pulls ++ [(.inr (.inl (at_, settleSizes atOpen)), .inr (.inl settled))])
  cases settled <;> exact ⟨tag, opened, room, generation, by first | exact state | rfl⟩

/-- What `remove_tcp` leaves in the table when it answers `Ok ()`. -/
theorem public_tcp_remove_ok_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss' : Socks} {h : sockets.TcpHandle} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.SocketSet.remove_tcp tcp udp ss h = ok (.Ok (), ss'))
    (named : tcpRemoveTcpCalls tcp ss.tcp h = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es) :
    ss' = { ss with tcp := ss'.tcp } ∧
    ss'.tcp.set = ss.tcp.set ∧ ss'.tcp.now = ss.tcp.now ∧ ss'.tcp.epoch = ss.tcp.epoch ∧
    ∃ slot es' number ans pulls atOpen settled,
      sockets.tcp.TcpSockets.row_of tcp ss.tcp h = ok (.Ok slot) ∧
      calls = (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])) ::
        (pulls ++ [(.inr (.inl (slot, settleSizes atOpen)), .inr (.inl settled))]) ∧
      (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
      (∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss'.tcp.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[slot]? = some e →
        ∃ e', es'[slot]? = some e' ∧ e'.tag = 0#u64 ∧ e'.opened = none ∧ e'.room = 0#usize ∧
          e'.generation = e.generation ∧ e'.state = (if settled then .Free else .Leaving)) ∧
      (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ slot → es[j]? = some e₀ →
        es'[j]? = some (tcpEntryAfterCalls j e₀ calls)) := by
  rcases StackEffect.socketSet_remove_tcp_iff.mp run with ⟨-, no, -⟩ | ⟨slot, _, row, removed, -, rfl⟩
  · cases no
  simp only [tcpRemoveTcpCalls, row, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at named
  obtain ⟨hS, hN, hEp, es', number, ans, pulls, atOpen, settled, kept⟩ := tcp_remove_entries entriesLaw removed named read
  exact ⟨rfl, hS, hN, hEp, slot, es', number, ans, pulls, atOpen, settled, row, kept⟩

/-- `release` ends with RELEASE taken and the entry left, or removes the entry, after a RELEASE the host
refused where the entry had a name. -/
private theorem tcp_release_cases {ts ts' : TcpSocks} {at_ : Usize} {calls : HostCalls}
    (run : sockets.tcp.TcpSockets.release tcp ts at_ = ok ts') (named : tcpReleaseCalls tcp ts at_ = ok calls) :
    (∃ nm host, sockets.tcp.TcpSockets.name_at tcp ts at_ = ok (some nm) ∧
      calls = [(.inl (.Release nm, tcpNoOctets), .inl (.Taken, []))] ∧
      sockets.tcp.TcpSockets.leave tcp { ts with host, called := true } at_ = ok ts') ∨
    ∃ first host rest,
      (first = [] ∧ sockets.tcp.TcpSockets.name_at tcp ts at_ = ok none ∨
        ∃ nm, sockets.tcp.TcpSockets.name_at tcp ts at_ = ok (some nm) ∧
          first = [(.inl (.Release nm, tcpNoOctets), .inl (.Refused .ConnectionDoesNotExist, []))]) ∧
      calls = first ++ rest ∧ sockets.tcp.TcpSockets.remove tcp { ts with host } at_ = ok ts' ∧
      tcpRemoveCalls tcp { ts with host } at_ = ok rest := by
  unfold tcpReleaseCalls at named
  rcases StackEffect.tcpSockets_release_iff.mp run with ⟨name_, removed⟩ | ⟨nm, answer, host, name_, call, done⟩
  · rw [name_, Std.bind_ok] at named
    exact .inr ⟨[], ts.host, calls, .inl ⟨rfl, name_⟩, rfl, removed, named⟩
  · rw [name_, Std.bind_ok] at named
    dsimp only at named
    rw [call, Std.bind_ok] at named
    rcases TcpTop.host_call_release_answer call with rfl | rfl
    · rcases done with ⟨-, left⟩ | ⟨other, -⟩
      · exact .inl ⟨nm, host, name_, (Library.ok_inj named).symm, left⟩
      · exact absurd rfl other
    · obtain ⟨rest, restNamed, named⟩ := Library.bind_ok_inv named
      rcases done with ⟨no, -⟩ | ⟨-, removed⟩
      · cases no
      · exact .inr ⟨_, host, rest, .inr ⟨nm, name_, rfl⟩, (Library.ok_inj named).symm, removed, restNamed⟩

/-- What `release_tcp` leaves in the table when it answers `Ok ()`. -/
theorem public_tcp_release_ok_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss' : Socks} {h : sockets.TcpHandle} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.SocketSet.release_tcp tcp udp ss h = ok (.Ok (), ss'))
    (named : tcpReleaseTcpCalls tcp ss.tcp h = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es) :
    ss' = { ss with tcp := ss'.tcp } ∧
    ss'.tcp.set = ss.tcp.set ∧ ss'.tcp.now = ss.tcp.now ∧ ss'.tcp.epoch = ss.tcp.epoch ∧
    ∃ slot es',
      sockets.tcp.TcpSockets.row_of tcp ss.tcp h = ok (.Ok slot) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss'.tcp.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[slot]? = some e →
        ∃ e', es'[slot]? = some e' ∧ e'.tag = 0#u64 ∧ e'.opened = none ∧ e'.room = 0#usize ∧
          e'.generation = e.generation ∧ (e'.state = .Leaving ∨ e'.state = .Free)) ∧
      (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ slot → es[j]? = some e₀ →
        es'[j]? = some (tcpEntryAfterCalls j e₀ calls)) ∧
      ((∃ nm, sockets.tcp.TcpSockets.name_at tcp ss.tcp slot = ok (some nm) ∧
          calls = [(.inl (.Release nm, tcpNoOctets), .inl (.Taken, []))]) ∨
       (∃ prefix_ number ans pulls atOpen settled,
          (prefix_ = [] ∧ sockets.tcp.TcpSockets.name_at tcp ss.tcp slot = ok none ∨
           ∃ nm, sockets.tcp.TcpSockets.name_at tcp ss.tcp slot = ok (some nm) ∧
             prefix_ = [(.inl (.Release nm, tcpNoOctets), .inl (.Refused .ConnectionDoesNotExist, []))]) ∧
          calls = prefix_ ++ (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])) ::
            (pulls ++ [(.inr (.inl (slot, settleSizes atOpen)), .inr (.inl settled))]) ∧
          (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
          (∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∧
          (settled = true → ∀ e, es[slot]? = some e → ∃ e', es'[slot]? = some e' ∧ e'.state = .Free))) := by
  rcases StackEffect.socketSet_release_tcp_iff.mp run with ⟨-, no, -⟩ | ⟨slot, _, row, released, -, rfl⟩
  · cases no
  simp only [tcpReleaseTcpCalls, row, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at named
  rcases tcp_release_cases released named with
    ⟨nm, _, name_, rfl, left⟩ | ⟨first, _, _, before, rfl, removed, restNamed⟩
  · obtain ⟨hS, hN, hEp, es', hRef, hLen, hAt, hOther⟩ := tcp_leave_entries entriesLaw left read
    exact ⟨rfl, hS, hN, hEp, slot, es', row, hRef, hLen, fun e here => ⟨_, hAt e here, rfl, rfl, rfl, rfl, .inl rfl⟩,
      fun j e₀ other here => (hOther j other).trans here, .inl ⟨nm, name_, rfl⟩⟩
  · obtain ⟨hS, hN, hEp, es', number, ans, pulls, atOpen, settled, rfl, answered, hPulls, hRef, hLen, hAt, hOther⟩ :=
      tcp_remove_entries entriesLaw removed restNamed read
    refine ⟨rfl, hS, hN, hEp, slot, es', row, hRef, hLen, fun e here => ?_, fun j e₀ other here => ?_,
      .inr ⟨first, number, ans, pulls, atOpen, settled, before, rfl, answered, hPulls, fun yes e here => ?_⟩⟩
    · obtain ⟨e', here', tag, opened, room, generation, state⟩ := hAt e here
      exact ⟨e', here', tag, opened, room, generation, by cases settled <;> simp_all⟩
    · rw [hOther j e₀ other here]
      rcases before with ⟨rfl, -⟩ | ⟨_, -, rfl⟩ <;> rfl
    · obtain ⟨e', here', -, -, -, -, state⟩ := hAt e here
      exact ⟨e', here', by rw [state, ite_eq_left yes]⟩

end StackGlue.Poll
