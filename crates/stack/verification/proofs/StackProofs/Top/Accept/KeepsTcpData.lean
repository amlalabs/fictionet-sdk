import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.KeepsNoHostCall
import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Glue.PollTcpDataCases
import StackProofs.Top.Glue.PollTcpDataLeft

/-! # The step law for `send_slice`, `send_written`, `recv_slice` and `consume`

`KeepsProgram` for the four calls, whatever they answer. Each makes one host call on TCP at most. A SEND takes
back the room its socket was given; a RECEIVE takes from what the program was shown the octets it gave.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec.HostCalls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings} {n : Nat} {m nx : PublicModel p}
  {seen : List (PublicObservation p)} {g told : Program} {r : Records} {step : Step} {items : List UdpItem}
  {tcpNow : Nat} {next : p.TcpTable} {call : PublicCall p before (before.withTcp next)}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {handle : sockets.TcpHandle}
  {slot : Usize}

/-- What the user calls say was received on a name is what TCP gave on it, and nothing was asked for on another. -/
private theorem gave_of_receives {nm : TcpName} {octets : List U8}
    (one : calls = [] ∨ ∃ who count data answer, calls = [(.inl (.ReceiveRead who count, data), .inl answer)])
    (receives : ReceivesOf (userCalls (tcpHostEvents calls)) nm octets) :
    (TcpTop.Gave nm (tcpHostEvents calls) octets ∧ takenOf calls nm.row ≤ octets.length) ∧
      ∀ c ∈ calls, ∀ who count data, c.1 = .inl (.ReceiveRead who count, data) → who = nm := by
  obtain ⟨parts, is, rfl⟩ := receives
  rcases one with rfl | ⟨who, count, data, ⟨answer, out⟩, rfl⟩
  · cases parts with
    | nil => exact ⟨⟨gave_nothing (calls := []) (by rintro _ _ _ _ ⟨⟩), Nat.zero_le _⟩, List.forall_mem_nil _⟩
    | cons => cases is
  · change [userCallOf (.ReceiveRead who count) data answer out] = _ at is
    cases parts with
    | nil => cases is
    | cons part rest =>
      obtain ⟨first, none_⟩ := List.cons.inj is
      obtain rfl := List.map_eq_nil_iff.mp none_.symm
      cases answer <;> cases first
      refine ⟨⟨by simpa [tcpHostEvents] using TcpTop.Gave.octets (nm := nm) count _ data out, by simp [takenOf, TcpTop.takenBy]⟩,
        fun c mem _ _ _ is => ?_⟩
      cases List.mem_singleton.mp mem
      cases is
      rfl

section
variable (stands : StandsWith codeOffsets s n before m g r) (saw : call.Saw m nx seen)
  (reached : PublicReached p (before.withTcp next) nx) (shown : StepOf call step)
  (read : UdpItemsOf (PublicObservation.udps seen) items)
  (tells : TellsOne codeOffsets s r (recordsSeen seen items) g told step)
  (clock : TcpClock g step tcpNow) (made : call.TcpCallsOf calls)
  (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu (fun _ => False) before.sockets.tcp calls next)
  (minted : handle.tag ≠ 0#u64) (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot))
  (epoch : next.epoch = before.sockets.tcp.epoch)
include stands saw reached shown read tells clock made ran minted row epoch

/-- After a call on the row of `handle` with one host call at most, no SET, that wrote the room and
the count of shown octets of the entry alone.
`taken` is what a RECEIVE of the call gave. -/
private theorem keeps_data {rooms shown' gave' : sockets.TcpHandle → List U8} {room : sockets.TcpEntry → Usize}
    {taken : List U8}
    (left : ∀ es, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es →
      ∃ es', p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref next.entries = ok es' ∧
        es'.length = es.length ∧ (∀ j, j ≠ slot → es'[j]? = es[j]?) ∧
        ∀ e, es[slot]? = some e → ∃ count, es'[slot]? = some { e with room := room e, shown := count } ∧
          e.shown.val ≤ count.val + taken.length)
    (one : calls = [] ∨ ∃ ask data answer, calls = [(.inl (ask, data), .inl answer)] ∧ ∀ nm setting, ask ≠ .Set nm setting)
    (receives : ∀ c ∈ calls, ∀ nm count data, c.1 = .inl (.ReceiveRead nm count, data) →
      nm.row = UScalar.cast .Usize handle.row)
    (gave : ∀ nm, g.nm handle = some nm →
      TcpTop.Gave nm (tcpHostEvents calls) taken ∧ takenOf calls nm.row ≤ taken.length)
    (is : told = { g with room := rooms, shown := shown', gave := gave' })
    (apart : ∀ k, k ≠ handle → rooms k = g.room k ∧ shown' k = g.shown k)
    (left_ : ∀ e, room e = e.room ∨ room e = 0#usize)
    (held : ∀ e, TcpNamed before.sockets handle e →
      (rooms handle).length = if e.room_epoch = before.sockets.tcp.epoch then (room e).val else 0)
    (here : shown' handle = (g.shown handle).drop taken.length) :
    ProgramOf codeOffsets s (before.withTcp next)
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨steps, rfl, records⟩ := saw_tcp_records saw made read
  rw [records] at tells ⊢
  obtain ⟨es, _, entries, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
  obtain ⟨es', entries', length, others, wrote⟩ := left es entries
  have quiet : ∀ c ∈ calls, (∀ report, c.2 ≠ .inr (.inr (.Up (.Report report)))) ∧
      ∀ nm setting data, c.1 ≠ .inl (.Set nm setting, data) := by
    rcases one with rfl | ⟨_, _, _, rfl, noSet⟩
    · exact List.forall_mem_nil _
    · intro c mem
      cases List.mem_singleton.mp mem
      exact ⟨nofun, fun nm setting _ is => by cases is; exact noSet nm setting rfl⟩
  obtain ⟨old, was, written⟩ := TcpRowWritten.of_entries (set' := (before.withTcp next).sockets) minted row entries
    entries' length (fun j e ne at_ => by
      rw [others j ne, tcpEntryAfterCalls_of_no_reports j e fun c mem => (quiet c mem).1]
      exact at_) epoch
  obtain ⟨_, wrote, marks⟩ := wrote old was
  have written := written _ wrote rfl
  have within : ∀ (nm : TcpName), ∀ c ∈ calls, TcpLayerTopJoin.NumbersWithin (· ≠ nm.row) c.1 c.2 := fun _ c mem =>
    (ran.1.within c mem).mono fun _ => False.elim
  subst is
  have onRow : ∀ c ∈ calls, OnRow (UScalar.cast .Usize handle.row) c := fun c mem =>
    ⟨fun nm setting data is => ((quiet c mem).2 nm setting data is).elim, receives c mem,
      (ran.1.within c mem).mono fun _ => False.elim⟩
  refine stands.keeps_written reached made ran.grew stands.tableFrom ran onRow shown tells clock rfl
    { Program.SameUdp.refl g with } stands.program.tcpTable (.refl _ _) written
    { Program.SameOthers.refl handle g with
      room := fun k ne => (apart k ne).1
      shown := fun k ne => (apart k ne).2 } rfl stands.program.tcpOnce
    { kept := fun _ => ⟨written.was.2.2,
        { stands.program.tcp handle old written.was with
          room := by rw [written.epoch]; exact held old written.was
          dated := fun some_ => by
            rw [written.epoch]
            rcases left_ old with same | none_
            · exact (stands.program.tcp handle old written.was).dated (same ▸ some_)
            · exact (some_ none_).elim }⟩
      gone := fun not_ => (not_ ((stands.program.tcps handle).mpr ⟨_, written.was⟩)).elim
      unreported := fun _ _ => reportsOn_nil fun _ report mem => ((quiet _ mem).1 report rfl).elim
      over := stands.over_after reached ran.grew rfl rfl
      shown := ?_
      ahead := fun nm has => ?_
      runs := fun nm has => ?_ }
  · change ShownWaits codeOffsets s _ (g.nm handle) (shown' handle)
    rw [here]
    exact stands.shown_after reached ran.grew rfl rfl (fun nm _ => within nm) fun nm has => (gave nm has).1
  · change RunAhead _ _ _ _ _ (shown' handle).length _
    rw [here]
    exact stands.ahead_received reached ran rfl rfl written.was has (gave nm has).1 (gave nm has).2 marks
  · change RunsWith (userCalls (r.tcpEvents ++ tcpHostEvents calls)) nm (g.options handle)
    rw [userCalls_append_tcpHostEvents]
    exact (stands.program.runs handle nm has).and_calls
      (noSetOn_hostCalls fun c mem who setting data is => ((quiet c mem).2 who setting data is).elim)

/-- After a call that made one SEND at most and took back the room of the socket. -/
private theorem keeps_send {gave' : sockets.TcpHandle → List U8} {room : sockets.TcpEntry → Usize}
    (left : ∀ es, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es →
      ∃ es', p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref next.entries = ok es' ∧
        es'.length = es.length ∧ (∀ j, j ≠ slot → es'[j]? = es[j]?) ∧
        ∀ e, es[slot]? = some e → es'[slot]? = some { e with room := room e })
    (one : calls = [] ∨ ∃ who len data answer, calls = [(.inl (.SendWritten who len false, data), .inl answer)])
    (is : told = { g with room := put g.room handle [], gave := gave' })
    (left_ : ∀ e, room e = e.room ∨ room e = 0#usize)
    (held : ∀ e, TcpNamed before.sockets handle e →
      (if e.room_epoch = before.sockets.tcp.epoch then (room e).val else 0) = 0) :
    ProgramOf codeOffsets s (before.withTcp next)
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have asked : ∀ c ∈ calls, ∀ who count data, c.1 ≠ .inl (.ReceiveRead who count, data) := by
    rcases one with rfl | ⟨_, _, _, _, rfl⟩
    · exact List.forall_mem_nil _
    · intro c mem
      cases List.mem_singleton.mp mem
      exact nofun
  exact keeps_data stands saw reached shown read tells clock made ran minted row epoch
    (fun es read => let ⟨es', read', length, others, wrote⟩ := left es read
      ⟨es', read', length, others, fun e here => ⟨e.shown, wrote e here, le_rfl⟩⟩)
    (one.imp_right fun ⟨_, _, _, _, is⟩ => ⟨_, _, _, is, fun _ _ => nofun⟩)
    (fun c mem who count data is => (asked c mem who count data is).elim) (taken := [])
    (fun _ _ => ⟨gave_nothing fun who count data _ mem => (asked _ mem who count data rfl).elim,
      (takenOf_eq_zero fun who count data _ mem => (asked _ mem who count data rfl).elim).le⟩) is
    (fun _ ne => ⟨by simp [put, ne], rfl⟩) left_ (fun e named => by simpa [put] using (held e named).symm) rfl

/-- After a call that gave octets of the socket, or made no host call. -/
private theorem keeps_receive {taken : Nat}
    (left : StackEffect.TcpShownLess p.tcp slot taken before.sockets.tcp { before.sockets.tcp with entries := next.entries })
    (one : calls = [] ∨ ∃ who count data answer, calls = [(.inl (.ReceiveRead who count, data), .inl answer)])
    (took : calls = [] ∧ told = g ∧ taken = 0 ∨ ∃ nm octets, g.nm handle = some nm ∧
      ReceivesOf (userCalls (recordsSeen seen items).tcpEvents) nm octets ∧
      told = { g with shown := put g.shown handle ((g.shown handle).drop octets.length) } ∧ taken = octets.length) :
    ProgramOf codeOffsets s (before.withTcp next)
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have keeps (shown' : sockets.TcpHandle → List U8) (octets : List U8) (all : taken = octets.length) :=
    keeps_data stands saw reached shown read tells clock made ran minted row epoch
      (room := (·.room)) (rooms := g.room) (shown' := shown') (gave' := g.gave) (taken := octets)
    (fun _ read =>
      tcp_shown_left (ts' := { before.sockets.tcp with entries := next.entries }) p.storage.tcpEntries
        (all ▸ left) read)
    (one.imp_right fun ⟨_, _, _, _, is⟩ => ⟨_, _, _, is, fun _ _ => nofun⟩)
  have held e named := (stands.program.tcp handle e named).room
  rcases took with ⟨rfl, is, none_⟩ | ⟨nm, octets, has, receives, is, all⟩
  · exact keeps g.shown [] none_ (List.forall_mem_nil _)
      (fun _ _ => ⟨gave_nothing (calls := []) (by rintro _ _ _ _ ⟨⟩), le_rfl⟩) is
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ => .inl rfl) held rfl
  obtain ⟨_, -, records⟩ := saw_tcp_records saw made read
  rw [records] at receives
  obtain ⟨gave, asked⟩ := gave_of_receives one receives
  refine keeps (put g.shown handle ((g.shown handle).drop octets.length)) octets all
    (fun c mem who count data at_ => asked c mem who count data at_ ▸ (stands.program.tcpTable.name_row has).2)
    (fun _ has' => Option.some.inj (has.symm.trans has') ▸ gave) is (fun _ ne => ⟨rfl, by simp [put, ne]⟩)
    (fun _ => .inl rfl) held
    (by simp [put])

end

theorem keepsProgram_tcpSendSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (data : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.SendError) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (answer, next)) :
    KeepsProgram codeOffsets s
      (PublicCall.tcpSendSlice (p := p) (before := before) handle minted data answer next ran) := by
  rw [StackEffect.tcp_view_send_slice] at ran
  rcases tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with refused | ⟨slot, _, selected⟩
  · have run := ran
    rw [sockets.tcp_data.TcpSockets.send_slice, refused, Std.bind_ok] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    apply keepsProgram_no_call rfl
    · simp only [PublicCall.TcpCallsOf, tcpSendSliceCalls, refused, Std.bind_ok]
    · exact fun program tells => tells.2.1 ▸ program.no_room fun held => (program.tcp_not_refused held refused).elim
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, made, went⟩ := public_tcp_send_slice_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) p.storage.tcpBuffers
    (fun _ _ place => ⟨fun owned => (TcpTop.row_wf_of_rel stands.reached.tcp.1 place owned).1, stands.reached.tcp.1.owned_of_send place⟩)
    ran
  obtain ⟨_, made', case_⟩ := tcp_send_slice_cases p.storage.tcpLayer ran
  obtain rfl := Library.ok_inj (made.symm.trans made')
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨gave', is⟩ : ∃ gave', told = { g with room := put g.room handle [], gave := gave' } := by
    cases answer with
    | Ok _ => exact ⟨_, told_.2.2.1⟩
    | Err _ => exact ⟨_, told_.2.1⟩
  obtain ⟨es, _, entries, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
  refine keeps_send stands saw reached shown read tells clock made went minted selected.selected
    (tcp_send_slice_left p.storage.tcpEntries selected entries ran).1
    (fun es read => (tcp_send_slice_left p.storage.tcpEntries selected read ran).2) ?_ is
    (fun _ => (ite_eq_or_eq _ _ _).symm) (fun e named => ?_)
  · cases case_ with
    | taken _ _ named _ => exact (tcpWriteCalls_one named).imp_right fun ⟨_, _, _, is⟩ => ⟨_, _, _, _, is⟩
    | _ => exact .inl rfl
  cases given : before.sockets.tcp.room_given with
  | true => simp
  | false =>
    have none_ : g.room handle = [] := by
      by_contra has
      obtain ⟨-, _, -, -, lent⟩ := stands.lent handle has
      cases given.symm.trans lent.given
    have was := (stands.program.tcp handle e named).room
    rw [none_] at was
    exact was.symm

theorem keepsProgram_tcpSendWritten (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
    (answer : core.result.Result Unit sockets.tcp.SendError) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.send_written p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    KeepsProgram codeOffsets s
      (PublicCall.tcpSendWritten (p := p) (before := before) handle minted count answer next ran) := by
  rw [StackEffect.tcp_view_send_written] at ran
  rcases tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with refused | ⟨slot, _, selected⟩
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans (tcpSockets_send_written_invalid_handle count refused))
    apply keepsProgram_no_call rfl
    · simp only [PublicCall.TcpCallsOf, tcpSendWrittenCalls, refused, Std.bind_ok]
    · exact fun program tells => tells.2.1 ▸ program.no_room fun held => (program.tcp_not_refused held refused).elim
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, made, went⟩ := public_tcp_send_written_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) p.storage.tcpEntries p.storage.tcpBuffers
    (fun _ _ place owned => (TcpTop.row_wf_of_rel stands.reached.tcp.1 place owned).1) ran
  obtain ⟨_, made', case_⟩ := tcp_send_written_cases (laws := p.storage.tcpLayer) p.storage.tcpEntries ran
  obtain rfl := Library.ok_inj (made.symm.trans made')
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨gave', is⟩ : ∃ gave', told = { g with room := put g.room handle [], gave := gave' } := by
    cases answer with
    | Ok _ => exact ⟨_, told_.2.2.1⟩
    | Err _ => exact ⟨_, told_.2.1⟩
  obtain ⟨es, _, entries, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
  refine keeps_send stands saw reached shown read tells clock made went minted selected.selected
    (tcp_send_written_left p.storage.tcpEntries selected entries ran).1
    (fun es read => (tcp_send_written_left p.storage.tcpEntries selected read ran).2) ?_ is (fun _ => .inr rfl)
    (fun _ _ => ite_self _)
  cases case_ with
  | called => exact .inr ⟨_, _, _, _, rfl⟩
  | _ => exact .inl rfl

theorem keepsProgram_tcpRecvSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8)
    (ran : sockets.calls.TcpCallsMutATcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)) :
    KeepsProgram codeOffsets s
      (PublicCall.tcpRecvSlice (p := p) (before := before) handle minted out answer next filled ran) := by
  rw [StackEffect.tcp_view_recv_slice] at ran
  rcases tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with refused | ⟨slot, _, selected⟩
  · have run := ran
    rw [sockets.tcp_data.TcpSockets.recv_slice, refused, Std.bind_ok] at run
    obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
    apply keepsProgram_no_call rfl
    · simp only [PublicCall.TcpCallsOf, tcpRecvSliceCalls, refused, Std.bind_ok]
    · exact fun program tells => tells.2.1 ▸ program
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, made, went⟩ := public_tcp_recv_slice_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) (fun _ _ place owned => (TcpTop.row_wf_of_rel stands.reached.tcp.1 place owned).2.1) ran
  obtain ⟨_, made', case_⟩ := tcp_recv_slice_cases p.storage.tcpLayer ran
  obtain rfl := Library.ok_inj (made.symm.trans made')
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨left, epoch⟩ := tcp_recv_slice_left selected.selected ran
  have keeps := fun taken => keeps_receive (taken := taken) stands saw reached shown read tells clock made went minted
    selected.selected epoch
  have one : calls = [] ∨ ∃ who count data answer, calls = [(.inl (.ReceiveRead who count, data), .inl answer)] := by
    cases case_ with
    | given _ _ _ named => exact tcpReadIntoCalls_one named
    | _ => exact .inl rfl
  cases answer with
  | Err _ => exact keeps 0 (left 0 nofun) one (.inl ⟨by cases case_ <;> rfl, told_.2.1, rfl⟩)
  | Ok count =>
    obtain ⟨-, nm, has, -, receives, -, is⟩ := told_
    refine keeps _ (left _ fun _ said => ?_) one (.inr ⟨nm, _, has, receives, is, rfl⟩)
    cases said
    cases case_ with
    | given row _ read => exact (stands.read_size minted row read).ge

theorem keepsProgram_tcpConsume (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
    (answer : core.result.Result Unit sockets.tcp.RecvError) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    KeepsProgram codeOffsets s
      (PublicCall.tcpConsume (p := p) (before := before) handle minted count answer next ran) := by
  rw [StackEffect.tcp_view_consume] at ran
  rcases tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with refused | ⟨slot, _, selected⟩
  · have run := ran
    rw [sockets.tcp_data.TcpSockets.consume, refused, Std.bind_ok] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    apply keepsProgram_no_call rfl
    · simp only [PublicCall.TcpCallsOf, tcpConsumeCalls, refused, Std.bind_ok]
    · exact fun program tells => tells.2.1 ▸ program
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, made, went⟩ := public_tcp_consume_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) ran
  obtain ⟨_, made', case_⟩ := tcp_consume_cases ran
  obtain rfl := Library.ok_inj (made.symm.trans made')
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨left, epoch⟩ := tcp_consume_left selected.selected ran
  have keeps := fun taken => keeps_receive (taken := taken) stands saw reached shown read tells clock made went minted
    selected.selected epoch
  have one : calls = [] ∨ ∃ who count data answer, calls = [(.inl (.ReceiveRead who count, data), .inl answer)] := by
    cases case_ with
    | took => exact .inr ⟨_, _, _, _, rfl⟩
    | _ => exact .inl rfl
  cases answer with
  | Err _ => exact keeps 0 (left 0 nofun) one (.inl ⟨by cases case_ <;> rfl, told_.2.1, rfl⟩)
  | Ok _ =>
    obtain ⟨nm, octets, has, length, -, receives, is⟩ := told_
    exact keeps count.val (left _ fun _ => le_rfl) one (.inr ⟨nm, octets, has, receives, length ▸ is, length.symm⟩)

#print axioms keepsProgram_tcpSendSlice
#print axioms keepsProgram_tcpSendWritten
#print axioms keepsProgram_tcpRecvSlice
#print axioms keepsProgram_tcpConsume

end StackAccept
