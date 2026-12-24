import StackProofs.Top.Accept.KeepsNoHostCall
import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollTcpDataCases
import StackProofs.Top.Glue.PollTcpDataLeft

/-! # The step law for `send_slice`, `recv_slice` and `consume`

`KeepsProgram` for the three calls, whatever they answer. Each makes one host call on TCP at most. A SEND takes
back the room its socket was given; a RECEIVE takes from what the program was shown the octets it gave.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings} {n : Nat} {m nx : PublicModel p}
  {seen : List (PublicObservation p)} {g told : Program} {r : Records} {step : Step} {items : List UdpItem}
  {tcpNow : Nat} {next : p.TcpTable} {call : PublicCall p before (before.withTcp next)}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {timed : Bool} {handle : sockets.TcpHandle}

/-- What the user calls say was received is what TCP gave on the name, and it gave nothing on another. -/
private theorem gave_of_receives {nm : TcpName} {octets : List U8}
    (one : calls = [] ∨ ∃ who count data answer, calls = [(.inl (.ReceiveRead who count, data), .inl answer)])
    (receives : ReceivesOf (userCalls (tcpHostEvents calls)) nm octets) :
    TcpTop.Gave nm (tcpHostEvents calls) octets ∧ ∀ other, other ≠ nm → TcpTop.Gave other (tcpHostEvents calls) [] := by
  obtain ⟨parts, is, rfl⟩ := receives
  rcases one with rfl | ⟨who, count, data, ⟨answer, out⟩, rfl⟩
  · cases parts with
    | nil => exact ⟨gave_nothing nofun, fun _ _ => gave_nothing nofun⟩
    | cons => cases is
  · change [userCallOf (.ReceiveRead who count) data answer out] = _ at is
    cases parts with
    | nil => cases is
    | cons part rest =>
      obtain ⟨first, none_⟩ := List.cons.inj is
      obtain rfl := List.map_eq_nil_iff.mp none_.symm
      cases answer <;> cases first
      refine ⟨by simpa using TcpTop.Gave.octets who count _ data out, fun other ne => gave_nothing fun _ _ _ _ mem => ?_⟩
      cases List.mem_singleton.mp mem
      exact ne.symm

section
variable (stands : StandsWith codeOffsets s n before m g r) (saw : call.Saw m nx seen)
  (reached : PublicReached p (before.withTcp next) nx) (shown : StepOf call step)
  (read : UdpItemsOf (PublicObservation.udps seen) items) (clock : TcpClock g step tcpNow)
  (made : call.TcpCallsOf calls)
  (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu (fun _ => False) timed before.sockets.tcp calls next)
include stands saw reached shown read clock made ran

/-- `one`: the call made one host call at most, and no SET. `left`: what the program was shown is what it was, less
what a RECEIVE of the call gave. -/
private theorem keeps_data {rooms shown' gave' : sockets.TcpHandle → List U8}
    (one : calls = [] ∨ ∃ ask data answer, calls = [(.inl (ask, data), .inl answer)] ∧ ∀ nm setting, ask ≠ .Set nm setting)
    (is : told = { g with room := rooms, shown := shown', gave := gave' })
    (table : TcpTableOf codeOffsets s (before.withTcp next).sockets { g with room := rooms } r)
    (left : ∀ k, ∃ taken : List U8, shown' k = (g.shown k).drop taken.length ∧
      ∀ nm, g.nm k = some nm → TcpTop.Gave nm (tcpHostEvents calls) taken) :
    ProgramOf codeOffsets s (before.withTcp next)
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨steps, rfl, records⟩ := tcp_records_seen saw made read
  rw [records]
  obtain ⟨noPoll, -, -, nothing, noClock, device⟩ := tcp_call_shown made shown
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, noClock] using clock
  obtain ⟨now, nowRan, at_, -⟩ := shown.device
  have quiet : ∀ nm, reportsOn nm (tcpHostEvents calls) = [] := by
    rcases one with rfl | ⟨_, _, _, rfl, -⟩ <;> exact fun _ => rfl
  have kept := Program.after_unnoted codeOffsets s told step (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
    { tcpLog := steps, tcpEvents := tcpHostEvents calls } g.tcpNow noPoll device quiet fun _ => rfl
  obtain ⟨limit, anyIp, settled⟩ := tcp_call_after (o := codeOffsets) (s := s) made shown told
    (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
    { tcpLog := steps, tcpEvents := tcpHostEvents calls } g.tcpNow
  subst is
  have ledger : TcpTableOf codeOffsets s (before.withTcp next).sockets
      { g with room := rooms, shown := shown', gave := gave' }
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) :=
    { tcps := table.tcps, tcpOnce := table.tcpOnce, unheld := table.unheld, tcpPlaces := table.tcpPlaces
      leaving := table.leaving, tcpRows := table.tcpRows
      tcp := fun h e named =>
        have was := table.tcp h e named
        ⟨was.named, was.nm, was.listens, was.icmp, was.abandoned, was.options, was.room⟩
      over := fun h nm over has => stands.over_after reached ran rfl rfl over has
      shown := fun k => by
        obtain ⟨taken, is, gave⟩ := left k
        show ShownWaits codeOffsets s _ (g.nm k) (shown' k)
        rw [is]
        exact stands.shown_after reached ran rfl rfl
          (fun _ _ c mem => (ran.1.within c mem).mono fun _ => False.elim) gave
      runs := fun h nm has => by
        show RunsWith (userCalls (r.tcpEvents ++ tcpHostEvents calls)) nm (g.options h)
        rw [userCalls_append_tcpHostEvents]
        refine (table.runs h nm has).and_calls (noSetOn_hostCalls ?_)
        rintro c mem who setting data is
        rcases one with rfl | ⟨_, _, _, rfl, noSet⟩
        · cases mem
        · obtain rfl := List.mem_singleton.mp mem
          cases is
          exact absurd rfl (noSet who setting) }
  exact stands.program.frame_tcp_records rfl (List.append_nil _) (List.append_nil _) (List.append_nil _)
    (Program.SameUdp.then ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ kept) (ledger.same kept)
    (limit.trans stands.program.limit) (anyIp.trans stands.program.anyIp) ⟨now, nowRan, at_⟩
    ⟨_, shown.addressing, rfl⟩
    (GivenOf.after (stands.program.given.frame rfl rfl rfl) codeOffsets s step _ _ _ nothing)
    (stands.program.tcpNow.trans (congrArg UScalar.val ran.2.2).symm) fun _ last => nomatch settled.symm.trans last

/-- A RECEIVE of the socket `handle`, or no host call. -/
private theorem keeps_receive (table : next.entries = before.sockets.tcp.entries ∧ next.epoch = before.sockets.tcp.epoch)
    (one : calls = [] ∨ ∃ who count data answer, calls = [(.inl (.ReceiveRead who count, data), .inl answer)])
    (took : calls = [] ∧ told = g ∨ ∃ nm octets, g.nm handle = some nm ∧
      ReceivesOf (userCalls (recordsSeen seen items).tcpEvents) nm octets ∧
      told = { g with shown := put g.shown handle ((g.shown handle).drop octets.length) }) :
    ProgramOf codeOffsets s (before.withTcp next)
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have kept := stands.program.tcpTable.same_table (set' := (before.withTcp next).sockets)
    (fun _ read => table.1.symm ▸ read) (tcpRan_keeps_rows ran) table.2
  have noSet := one.imp_right fun ⟨_, _, _, _, is⟩ => ⟨_, _, _, is, fun _ _ => nofun⟩
  rcases took with ⟨rfl, is⟩ | ⟨nm, octets, has, receives, is⟩
  · exact keeps_data stands saw reached shown read clock made ran noSet is kept
      fun _ => ⟨[], rfl, fun _ _ => gave_nothing nofun⟩
  obtain ⟨steps, -, records⟩ := tcp_records_seen saw made read
  rw [records] at receives
  obtain ⟨here, others⟩ := gave_of_receives one receives
  refine keeps_data stands saw reached shown read clock made ran noSet is kept fun k => ?_
  by_cases eq : k = handle
  · subst eq
    exact ⟨octets, by simp [put], fun nm' has' => Option.some.inj (has.symm.trans has') ▸ here⟩
  · refine ⟨[], by simp [put, eq], fun nm' has' => others nm' fun same => ?_⟩
    have held := stands.program.tcpTable.name_row has
    exact stands.program.tcpTable.others_apart held.1 eq has' (same ▸ held.2)

end

theorem keepsProgram_tcpSendSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (data : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.SendError) (next : p.TcpTable)
    (ran : sockets.tcp_data.TcpSockets.send_slice p.tcp before.sockets.tcp handle data = ok (answer, next)) :
    KeepsProgram codeOffsets s
      (PublicCall.tcpSendSlice (p := p) (before := before) handle minted data answer next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw _ reached shown read tells _ clock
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
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨gave', is⟩ : ∃ gave', told = { g with room := put g.room handle [], gave := gave' } := by
    cases answer with
    | Ok _ => exact ⟨_, told_.2.2.1⟩
    | Err _ => exact ⟨_, told_.2.1⟩
  refine keeps_data stands saw reached shown read clock made went
    (one.imp_right fun ⟨_, _, _, is⟩ => ⟨_, _, _, is, fun _ _ => nofun⟩) is ?_ fun _ => ⟨[], rfl, fun _ _ => ?_⟩
  · obtain ⟨epoch, ⟨entries, why⟩ | ⟨slot, entry, dropped, selected, written, host, entries⟩⟩ :=
      tcp_send_slice_left p.storage.tcpEntries ran
    · refine (stands.program.no_room fun held => ?_).tcpTable.same_table (fun _ read => entries.symm ▸ read)
        (tcpRan_keeps_rows went) epoch
      rcases why with refused | none_
      · exact (stands.program.tcp_not_refused held refused).elim
      · by_contra has
        obtain ⟨-, _, -, lent⟩ := stands.lent handle has
        cases none_.symm.trans lent.given
    · exact (stands.program.tcp_room minted selected (count := entry.room_epoch) written (held := []) (by simp)).same_table
        (fun _ read => entries.symm ▸ read) ((tcpRan_keeps_rows went).trans (tcpSockets_rows_of_host host).symm)
        (epoch.trans (congrArg (·.epoch) written.frame).symm)
  · refine gave_nothing fun _ _ _ _ mem => ?_
    rcases one with rfl | ⟨_, _, _, rfl⟩
    · cases mem
    · cases List.mem_singleton.mp mem

theorem keepsProgram_tcpRecvSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8)
    (ran : sockets.tcp_data.TcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)) :
    KeepsProgram codeOffsets s
      (PublicCall.tcpRecvSlice (p := p) (before := before) handle minted out answer next filled ran) := by
  intro n m nx seen g told r step items tcpNow stands saw _ reached shown read tells _ clock
  obtain ⟨calls, made, went⟩ := public_tcp_recv_slice_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) (fun _ _ place => (open_resolution_rows_ringWf stands.reached.tcp place).2) ran
  obtain ⟨_, made', case_⟩ := tcp_recv_slice_cases p.storage.tcpLayer ran
  obtain rfl := Library.ok_inj (made.symm.trans made')
  have told_ := tells.1
  rw [shown.said] at told_
  refine keeps_receive stands saw reached shown read clock made went (handle := handle) (tcp_recv_slice_left ran) ?_ ?_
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
  intro n m nx seen g told r step items tcpNow stands saw _ reached shown read tells _ clock
  obtain ⟨calls, made, went⟩ := public_tcp_consume_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) (timed := false) ran
  obtain ⟨_, made', case_⟩ := tcp_consume_cases ran
  obtain rfl := Library.ok_inj (made.symm.trans made')
  have told_ := tells.1
  rw [shown.said] at told_
  refine keeps_receive stands saw reached shown read clock made went (handle := handle) (tcp_consume_left ran) ?_ ?_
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
