import StackProofs.Top.Accept.KeepsNoHostCall
import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Glue.PollTcpDataCases
import StackProofs.Top.Glue.PollTcpDataLeft

/-! # The step law for `send_slice`, `recv_slice` and `consume`

`KeepsProgram` for the three calls, whatever they answer. Each makes one host call on TCP at most. A SEND takes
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
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {timed : Bool} {handle : sockets.TcpHandle}
  {slot : Usize}

/-- What the user calls say was received on a name is what TCP gave on it, and nothing was asked for on another. -/
private theorem gave_of_receives {nm : TcpName} {octets : List U8}
    (one : calls = [] ∨ ∃ who count data answer, calls = [(.inl (.ReceiveRead who count, data), .inl answer)])
    (receives : ReceivesOf (userCalls (tcpHostEvents calls)) nm octets) :
    TcpTop.Gave nm (tcpHostEvents calls) octets ∧
      ∀ c ∈ calls, ∀ who count data, c.1 = .inl (.ReceiveRead who count, data) → who = nm := by
  obtain ⟨parts, is, rfl⟩ := receives
  rcases one with rfl | ⟨who, count, data, ⟨answer, out⟩, rfl⟩
  · cases parts with
    | nil => exact ⟨gave_nothing nofun, nofun⟩
    | cons => cases is
  · change [userCallOf (.ReceiveRead who count) data answer out] = _ at is
    cases parts with
    | nil => cases is
    | cons part rest =>
      obtain ⟨first, none_⟩ := List.cons.inj is
      obtain rfl := List.map_eq_nil_iff.mp none_.symm
      cases answer <;> cases first
      refine ⟨by simpa using TcpTop.Gave.octets (nm := nm) count _ data out, fun c mem _ _ _ is => ?_⟩
      cases List.mem_singleton.mp mem
      cases is
      rfl

section
variable (stands : StandsWith codeOffsets s n before m g r) (saw : call.Saw m nx seen)
  (reached : PublicReached p (before.withTcp next) nx) (shown : StepOf call step)
  (read : UdpItemsOf (PublicObservation.udps seen) items)
  (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
  (clock : TcpClock g step tcpNow) (made : call.TcpCallsOf calls)
  (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu (fun _ => False) timed before.sockets.tcp calls next)
  (minted : handle.tag ≠ 0#u64) (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot))
  (epoch : next.epoch = before.sockets.tcp.epoch)
include stands saw reached shown read tells clock made ran minted row epoch

/-- After a call on the row of `handle` with one host call at most, no SET, that wrote the room of the entry alone.
`taken` is what a RECEIVE of the call gave. -/
private theorem keeps_data {rooms shown' gave' : sockets.TcpHandle → List U8} {room : sockets.TcpEntry → Usize}
    {taken : List U8}
    (left : ∀ es, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es →
      ∃ es', p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref next.entries = ok es' ∧
        es'.length = es.length ∧ (∀ j, j ≠ slot → es'[j]? = es[j]?) ∧
        ∀ e, es[slot]? = some e → es'[slot]? = some { e with room := room e })
    (one : calls = [] ∨ ∃ ask data answer, calls = [(.inl (ask, data), .inl answer)] ∧ ∀ nm setting, ask ≠ .Set nm setting)
    (receives : ∀ c ∈ calls, ∀ nm count data, c.1 = .inl (.ReceiveRead nm count, data) →
      nm.row = UScalar.cast .Usize handle.row)
    (gave : ∀ nm, g.nm handle = some nm → TcpTop.Gave nm (tcpHostEvents calls) taken)
    (is : told = { g with room := rooms, shown := shown', gave := gave' })
    (apart : ∀ k, k ≠ handle → rooms k = g.room k ∧ shown' k = g.shown k)
    (held : ∀ e, TcpNamed before.sockets handle e →
      (rooms handle).length = if e.room_epoch = before.sockets.tcp.epoch then (room e).val else 0)
    (here : shown' handle = (g.shown handle).drop taken.length) :
    ProgramOf codeOffsets s (before.withTcp next)
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨steps, rfl, records⟩ := saw_tcp_records saw made read
  rw [records] at tells ⊢
  obtain ⟨-, ⟨es, entries, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨es', entries', length, others, wrote⟩ := left es entries
  have quiet : ∀ c ∈ calls, (∀ report, c.2 ≠ .inr (.inr (.Up (.Report report)))) ∧
      ∀ nm setting data, c.1 ≠ .inl (.Set nm setting, data) := by
    rcases one with rfl | ⟨_, _, _, rfl, noSet⟩
    · exact nofun
    · intro c mem
      cases List.mem_singleton.mp mem
      exact ⟨nofun, fun nm setting _ is => by cases is; exact noSet nm setting rfl⟩
  obtain ⟨old, was, written⟩ := TcpRowWritten.of_entries (set' := (before.withTcp next).sockets) minted row entries
    entries' length (fun j e ne at_ => by
      rw [others j ne, tcpEntryAfterCalls_of_no_reports j e fun c mem => (quiet c mem).1]
      exact at_) epoch
  have written := written _ (wrote old was) rfl
  have within : ∀ (nm : TcpName), ∀ c ∈ calls, TcpLayerTopJoin.NumbersWithin (· ≠ nm.row) c.1 c.2 := fun _ c mem =>
    (ran.1.within c mem).mono fun _ => False.elim
  subst is
  have onRow : ∀ c ∈ calls, OnRow (UScalar.cast .Usize handle.row) c := fun c mem =>
    ⟨fun nm setting data is => ((quiet c mem).2 nm setting data is).elim, receives c mem,
      (ran.1.within c mem).mono fun _ => False.elim⟩
  refine stands.keeps_written reached made ran stands.reached.tcpLive ran onRow shown tells clock rfl
    { Program.SameUdp.refl g with } stands.program.tcpTable (.refl _ _) written ?_ rfl stands.program.tcpOnce
    { kept := fun _ => ⟨written.was.2.2,
        { stands.program.tcp handle old written.was with room := by rw [written.epoch]; exact held old written.was }⟩
      gone := fun not_ => (not_ ((stands.program.tcps handle).mpr ⟨_, written.was⟩)).elim
      unreported := fun _ _ => reportsOn_nil fun _ report mem => ((quiet _ mem).1 report rfl).elim
      over := stands.over_after reached ran rfl rfl
      shown := ?_
      runs := fun nm has => ?_ }
  · constructor <;> intro k ne <;> simp_all
  · change ShownWaits codeOffsets s _ (g.nm handle) (shown' handle)
    rw [here]
    exact stands.shown_after reached ran rfl rfl (fun nm _ => within nm) gave
  · change RunsWith (userCalls (r.tcpEvents ++ tcpHostEvents calls)) nm (g.options handle)
    rw [userCalls_append_tcpHostEvents]
    exact (stands.program.runs handle nm has).and_calls
      (noSetOn_hostCalls fun c mem who setting data is => ((quiet c mem).2 who setting data is).elim)

/-- After a call that gave octets of the socket, or made no host call. -/
private theorem keeps_receive (entries : next.entries = before.sockets.tcp.entries)
    (one : calls = [] ∨ ∃ who count data answer, calls = [(.inl (.ReceiveRead who count, data), .inl answer)])
    (took : calls = [] ∧ told = g ∨ ∃ nm octets, g.nm handle = some nm ∧
      ReceivesOf (userCalls (recordsSeen seen items).tcpEvents) nm octets ∧
      told = { g with shown := put g.shown handle ((g.shown handle).drop octets.length) }) :
    ProgramOf codeOffsets s (before.withTcp next)
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have keeps (shown' : sockets.TcpHandle → List U8) (taken : List U8) :=
    keeps_data stands saw reached shown read tells clock made ran minted row epoch
      (room := (·.room)) (rooms := g.room) (shown' := shown') (gave' := g.gave) (taken := taken)
    (fun es read => ⟨es, entries ▸ read, rfl, fun _ _ => rfl, fun _ at_ => at_⟩)
    (one.imp_right fun ⟨_, _, _, _, is⟩ => ⟨_, _, _, is, fun _ _ => nofun⟩)
  have held e named := (stands.program.tcp handle e named).room
  rcases took with ⟨rfl, is⟩ | ⟨nm, octets, has, receives, is⟩
  · exact keeps g.shown [] nofun (fun _ _ => gave_nothing nofun) is (fun _ _ => ⟨rfl, rfl⟩) held rfl
  obtain ⟨_, -, records⟩ := saw_tcp_records saw made read
  rw [records] at receives
  obtain ⟨gave, asked⟩ := gave_of_receives one receives
  refine keeps (put g.shown handle ((g.shown handle).drop octets.length)) octets
    (fun c mem who count data at_ => asked c mem who count data at_ ▸ (stands.program.tcpTable.name_row has).2)
    (fun _ has' => Option.some.inj (has.symm.trans has') ▸ gave) is (fun _ ne => ⟨rfl, by simp [put, ne]⟩) held
    (by simp [put])

end

theorem keepsProgram_tcpSendSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (data : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.SendError) (next : p.TcpTable)
    (ran : sockets.tcp_data.TcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (answer, next)) :
    KeepsProgram codeOffsets s
      (PublicCall.tcpSendSlice (p := p) (before := before) handle minted data answer next ran) := by
  rcases tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with refused | ⟨slot, _, selected⟩
  · have run := ran
    rw [sockets.tcp_data.TcpSockets.send_slice, refused, Std.bind_ok] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    refine keepsProgram_no_call
      (call := PublicCall.tcpSendSlice (p := p) (before := before) handle minted data _ _ ran) rfl ?_ ?_
    · simp only [PublicCall.TcpCallsOf, tcpSendSliceCalls, refused, Std.bind_ok]
    · intro _ _ _ _ _ program tells
      exact tells.2.1 ▸ program.no_room fun held => (program.tcp_not_refused held refused).elim
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, made, went⟩ := public_tcp_send_slice_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) p.storage.tcpBuffers
    (fun _ _ place => ⟨(open_resolution_rows_ringWf stands.reached.tcp place).1, stands.reached.tcp.owned_of_send place⟩)
    ran
  have one : calls = [] ∨ ∃ who len taken, calls = [(.inl (.SendWritten who len false, taken), .inl (.Taken, []))] := by
    obtain ⟨_, made', case_⟩ := tcp_send_slice_cases p.storage.tcpLayer ran
    obtain rfl := Library.ok_inj (made.symm.trans made')
    cases case_ with
    | taken _ _ named => exact tcpWriteCalls_one named
    | _ => exact .inl rfl
  have asked : ∀ c ∈ calls, ∀ who count data, c.1 ≠ .inl (.ReceiveRead who count, data) := by
    rcases one with rfl | ⟨_, _, _, rfl⟩
    · exact nofun
    · intro c mem
      cases List.mem_singleton.mp mem
      exact nofun
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨gave', is⟩ : ∃ gave', told = { g with room := put g.room handle [], gave := gave' } := by
    cases answer with
    | Ok _ => exact ⟨_, told_.2.2.1⟩
    | Err _ => exact ⟨_, told_.2.1⟩
  obtain ⟨-, ⟨es, entries, -⟩, -⟩ := stands.program.tcpPlaces
  refine keeps_data stands saw reached shown read tells clock made went minted selected.selected
    (tcp_send_slice_left p.storage.tcpEntries selected entries ran).1
    (fun es read => (tcp_send_slice_left p.storage.tcpEntries selected read ran).2)
    (one.imp_right fun ⟨_, _, _, is⟩ => ⟨_, _, _, is, fun _ _ => nofun⟩)
    (fun c mem who count data is => (asked c mem who count data is).elim) (taken := [])
    (fun _ _ => gave_nothing fun who count data _ mem => (asked _ mem who count data rfl).elim) is
    (fun _ ne => ⟨by simp [put, ne], rfl⟩) (fun e named => ?_) rfl
  cases given : before.sockets.tcp.room_given with
  | true => simp [put]
  | false =>
    have none_ : g.room handle = [] := by
      by_contra has
      obtain ⟨-, _, -, lent⟩ := stands.lent handle has
      cases given.symm.trans lent.given
    have was := (stands.program.tcp handle e named).room
    rw [none_] at was
    simpa [put] using was

theorem keepsProgram_tcpRecvSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8)
    (ran : sockets.tcp_data.TcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)) :
    KeepsProgram codeOffsets s
      (PublicCall.tcpRecvSlice (p := p) (before := before) handle minted out answer next filled ran) := by
  rcases tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with refused | ⟨slot, _, selected⟩
  · have run := ran
    rw [sockets.tcp_data.TcpSockets.recv_slice, refused, Std.bind_ok] at run
    obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
    refine keepsProgram_no_call
      (call := PublicCall.tcpRecvSlice (p := p) (before := before) handle minted out _ _ _ ran) rfl ?_ ?_
    · simp only [PublicCall.TcpCallsOf, tcpRecvSliceCalls, refused, Std.bind_ok]
    · intro _ _ _ _ _ program tells
      exact tells.2.1 ▸ program
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, made, went⟩ := public_tcp_recv_slice_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) (fun _ _ place => (open_resolution_rows_ringWf stands.reached.tcp place).2) ran
  obtain ⟨_, made', case_⟩ := tcp_recv_slice_cases p.storage.tcpLayer ran
  obtain rfl := Library.ok_inj (made.symm.trans made')
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨entries, epoch⟩ := tcp_recv_slice_left ran
  refine keeps_receive stands saw reached shown read tells clock made went minted selected.selected epoch entries ?_ ?_
  · cases case_ with
    | given _ _ named => exact tcpReadIntoCalls_one named
    | _ => exact .inl rfl
  · cases answer with
    | Err _ => exact .inl ⟨by cases case_ <;> rfl, told_.2.1⟩
    | Ok _ =>
      obtain ⟨-, nm, has, -, receives, -, is⟩ := told_
      exact .inr ⟨nm, _, has, receives, is⟩

theorem keepsProgram_tcpConsume (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (count : Usize)
    (answer : core.result.Result Unit sockets.tcp.RecvError) (next : p.TcpTable)
    (ran : sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok (answer, next)) :
    KeepsProgram codeOffsets s
      (PublicCall.tcpConsume (p := p) (before := before) handle minted count answer next ran) := by
  rcases tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with refused | ⟨slot, _, selected⟩
  · have run := ran
    rw [sockets.tcp_data.TcpSockets.consume, refused, Std.bind_ok] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    refine keepsProgram_no_call
      (call := PublicCall.tcpConsume (p := p) (before := before) handle minted count _ _ ran) rfl ?_ ?_
    · simp only [PublicCall.TcpCallsOf, tcpConsumeCalls, refused, Std.bind_ok]
    · intro _ _ _ _ _ program tells
      exact tells.2.1 ▸ program
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, made, went⟩ := public_tcp_consume_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) (timed := false) ran
  obtain ⟨_, made', case_⟩ := tcp_consume_cases ran
  obtain rfl := Library.ok_inj (made.symm.trans made')
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨entries, epoch⟩ := tcp_consume_left ran
  refine keeps_receive stands saw reached shown read tells clock made went minted selected.selected epoch entries ?_ ?_
  · cases case_ with
    | took => exact .inr ⟨_, _, _, _, rfl⟩
    | _ => exact .inl rfl
  · cases answer with
    | Err _ => exact .inl ⟨by cases case_ <;> rfl, told_.2.1⟩
    | Ok _ =>
      obtain ⟨nm, octets, has, length, -, receives, is⟩ := told_
      exact .inr ⟨nm, octets, has, receives, length ▸ is⟩

#print axioms keepsProgram_tcpSendSlice
#print axioms keepsProgram_tcpRecvSlice
#print axioms keepsProgram_tcpConsume

end StackAccept
