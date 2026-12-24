import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.TellsTcpAdd
import StackProofs.Top.Accept.TellsTcpOptions
import StackProofs.Top.Accept.TellsTcpRefused
import StackProofs.Top.Accept.TellsTcpTakes

/-! # `Tells` for one call of a program

`TellsCall o s call`: from what stands before the call, and at the step its native code made, there is a
ledger after the call with which the clause `Tells` holds. It is the shape the last join asks for every
call; here it is proved for

* the calls that call no layer and are on no socket (the reads, `pollAt`, `pollDelay`, `setRoutes`,
  `drawPort`, `udpMaxSizes`), and `setReceiveLimit`;
* `addTcp`, `setTcpOptions`, `takeTcpIcmpError` and `takeAbandoned`, whatever they answer;
* `removeTcp`, `releaseTcp` and `abortTcp` answering `Err`.

NOT PROVED here: every other call. The polls, the other settings, the other calls on a TCP socket and the
calls on a UDP socket have no `TellsCall` in this file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings}

/-- What the call told its caller is true of the records after it, for the step of the model its native
code made (`PublicCall.Saw`). -/
def TellsCall (o : Offsets) (s : Settings) {before after : p.State} (call : PublicCall p before after) : Prop :=
  ∀ {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {g : Program} {r : Records}
    {step : Step} {items : List UdpItem},
    StandsWith o s n before m g r → call.Saw m next seen → StepOf call step →
    UdpItemsOf (PublicObservation.udps seen) items →
    ∃ told, Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step ∧
      DraftAsPlaced after.sockets told step.call

/-- A call that saw nothing, from the two arms of `Tells` with no call on record. -/
private theorem tellsCall_quiet {call : PublicCall p before after}
    (quiet : ∀ {m next : PublicModel p} {seen : List (PublicObservation p)}, call.Saw m next seen → seen = [])
    (placed : ∀ told, DraftAsPlaced after.sockets told (shownBy call))
    (tells : ∀ {n : Nat} {m : PublicModel p} {g : Program} {r : Records} (step : Step),
      StandsWith o s n before m g r → ∃ told, TellsTcp o s (r.and {}) step [] g told (shownBy call) ∧
        TellsUdp s (r.and {}) step.addressing [] [] g told (shownBy call) ∧
        (onInterface (shownBy call) = true → told = g)) : TellsCall o s call := by
  intro n m next seen g r step items stands saw shown read
  obtain rfl := quiet saw
  obtain rfl := no_items read rfl
  obtain ⟨told, onTcp, onUdp, same⟩ := tells step stands
  rw [← shown.said] at onTcp onUdp same
  exact ⟨told, ⟨onTcp, onUdp, same⟩, by rw [shown.said]; exact placed told⟩

/-- A call that calls no layer and is on no socket tells nothing of the sockets. -/
theorem tellsCall_interface (call : PublicCall p before after) (free : call.layerFree = true)
    (on : onInterface (shownBy call) = true) : TellsCall o s call := by
  refine tellsCall_quiet (fun saw => (saw.of_free free).1) (fun told => ?_) (fun step stands => ⟨_, ?_, ?_, fun _ => rfl⟩)
  all_goals cases call <;>
    first
    | exact nomatch free
    | exact nomatch on
    | exact trivial
    | exact rfl
    | exact ⟨rfl, rfl⟩

theorem tellsCall_setReceiveLimit (limit : Usize) (next : Stack p.R p.MB)
    (ran : tx.Stack.set_receive_limit before.ifaceState.stack limit = ok next) :
    TellsCall o s (PublicCall.setReceiveLimit (p := p) (before := before) limit next ran) :=
  tellsCall_quiet (fun saw => saw.of_receiveLimit.1) (fun _ => trivial)
    fun _ _ => ⟨_, rfl, ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem tellsCall_addTcp (answer : core.result.Result sockets.TcpHandle sockets.Full) (next : p.Sockets)
    (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (answer, next)) :
    TellsCall o s (PublicCall.addTcp (p := p) (before := before) answer next ran) := by
  refine tellsCall_quiet (fun saw => (saw.of_free rfl).1) (fun _ => trivial) fun step stands => ?_
  cases answer with
  | Ok h => exact ⟨_, tellsTcp_add_given stands.program ran _ step, ⟨rfl, rfl⟩, nofun⟩
  | Err e => exact ⟨_, tellsTcp_add_refused stands.program stands.table ran _ step, ⟨rfl, rfl⟩, nofun⟩

theorem tellsCall_takeTcpIcmpError (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle)
    (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.take_icmp_error p.tcp before.sockets.tcp handle = ok (answer, next)) :
    TellsCall o s (PublicCall.takeTcpIcmpError (p := p) (before := before) handle minted answer next ran) := by
  refine tellsCall_quiet (fun saw => (saw.of_free rfl).1) (fun _ => trivial) fun step stands => ?_
  cases answer with
  | Ok told => exact ⟨_, tellsTcp_error_ok stands.program minted ran _ step, ⟨rfl, rfl⟩, nofun⟩
  | Err e => exact ⟨_, tellsTcp_error_refused stands.program ran _ step, ⟨rfl, rfl⟩, nofun⟩

theorem tellsCall_takeAbandoned (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result U64 sockets.InvalidHandle) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.take_abandoned p.tcp before.sockets.tcp handle = ok (answer, next)) :
    TellsCall o s (PublicCall.takeAbandoned (p := p) (before := before) handle minted answer next ran) := by
  refine tellsCall_quiet (fun saw => (saw.of_free rfl).1) (fun _ => trivial) fun step stands => ?_
  cases answer with
  | Ok count => exact ⟨_, tellsTcp_abandoned_ok stands.program minted ran _ step, ⟨rfl, rfl⟩, nofun⟩
  | Err e => exact ⟨_, tellsTcp_abandoned_refused stands.program ran _ step, ⟨rfl, rfl⟩, nofun⟩

theorem tellsCall_removeTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next)) :
    TellsCall o s (PublicCall.removeTcp (p := p) (before := before) handle minted (.Err e) next ran) :=
  tellsCall_quiet
    (fun saw => (saw.of_no_call (by
      simp [PublicCall.TcpCallsOf, tcpRemoveTcpCalls, (socketSet_remove_tcp_invalid_handle_iff.mp ran).1,
        core.result.Result.Insts.CoreOpsTry.branch])).1)
    (fun _ => trivial)
    fun step stands => ⟨_, tellsTcp_remove_refused stands.program ran _ step, ⟨rfl, rfl⟩, nofun⟩

theorem tellsCall_releaseTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.Sockets)
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (.Err e, next)) :
    TellsCall o s (PublicCall.releaseTcp (p := p) (before := before) handle minted (.Err e) next ran) :=
  tellsCall_quiet
    (fun saw => (saw.of_no_call (by
      simp [PublicCall.TcpCallsOf, tcpReleaseTcpCalls, (socketSet_release_tcp_invalid_handle_readback ran).1,
        core.result.Result.Insts.CoreOpsTry.branch])).1)
    (fun _ => trivial)
    fun step stands => ⟨_, tellsTcp_release_refused stands.program ran _ step, ⟨rfl, rfl⟩, nofun⟩

theorem tellsCall_abortTcp_refused (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (e : sockets.InvalidHandle) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Err e, next)) :
    TellsCall o s (PublicCall.abortTcp (p := p) (before := before) handle minted (.Err e) next ran) :=
  tellsCall_quiet
    (fun saw => (saw.of_no_call (by
      simp [PublicCall.TcpCallsOf, tcpAbortCalls, (tcpSockets_abort_err_spec ran).1,
        core.result.Result.Insts.CoreOpsTry.branch])).1)
    (fun _ => trivial)
    fun step stands => ⟨_, tellsTcp_abort_refused stands.program ran _ step, ⟨rfl, rfl⟩, nofun⟩

/-- A call on the TCP table alone, from its arm of `TellsTcp` at the host calls it made. -/
theorem tellsCall_tcp {call : PublicCall p before after} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (has : call.TcpCallsOf calls) (placed : ∀ told, DraftAsPlaced after.sockets told (shownBy call))
    (onUdp : ∀ (r : Records) (step : Step) (g told : Program),
      TellsUdp s r step.addressing [] [] g told (shownBy call))
    (onSocket : onInterface (shownBy call) = false)
    (tells : ∀ {n : Nat} {m : PublicModel p} {g : Program} {r : Records} (steps : List TcpLayerTopJoin.TcpSettleEv)
      (step : Step), StandsWith o s n before m g r → StepOf call step →
      call.Saw m (m.tcpRan steps calls) (tcpRanSeen steps calls) →
      ∃ told, TellsTcp o s (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) step
        (userCalls (tcpHostEvents calls)) g told (shownBy call)) : TellsCall o s call := by
  intro n m next seen g r step items stands saw shown read
  obtain ⟨calls', steps, has', -, rfl, rfl⟩ := saw_tcp_step saw has
  obtain rfl := has'.unique has
  obtain rfl := no_items read (udps_tcpRanSeen steps calls')
  obtain ⟨told, onTcp⟩ := tells steps step stands shown saw
  rw [recordsSeen_tcpRanSeen]
  refine ⟨told, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [shown.said]; exact onTcp
  · rw [shown.said]; exact onUdp _ step g told
  · rw [shown.said, onSocket]; exact nofun
  · rw [shown.said]; exact placed told

theorem tellsCall_setTcpOptions (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (options : sockets.tcp.TcpOptions) (answer : core.result.Result Unit sockets.tcp.OptionsError)
    (next : p.TcpTable)
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle options = ok (answer, next)) :
    TellsCall o s (PublicCall.setTcpOptions (p := p) (before := before) handle minted options answer next ran) := by
  obtain ⟨calls, named, -⟩ := public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := 0#u32)
    (opens := fun _ => True) (timed := true) ran
  refine tellsCall_tcp named (fun _ => trivial) (fun _ _ _ _ => ⟨rfl, rfl⟩) rfl
    fun steps step stands shown saw => ?_
  cases answer with
  | Ok done => exact ⟨_, tellsTcp_options_ok stands.program minted ran named _ rfl step⟩
  | Err e =>
    obtain rfl : calls = [] := by
      rcases tcpSockets_set_options_err_spec ran with ⟨-, refused⟩ | ⟨-, zero⟩
      · simpa [tcpSetOptionsCalls, refused] using named.symm
      · rcases tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with refused | ⟨_, _, at_⟩
        · simpa [tcpSetOptionsCalls, refused] using named.symm
        · simpa [tcpSetOptionsCalls, at_.selected, zero] using named.symm
    exact ⟨_, tellsTcp_options_refused stands.program ran _ step⟩

#print axioms tellsCall_interface
#print axioms tellsCall_setReceiveLimit
#print axioms tellsCall_addTcp
#print axioms tellsCall_takeTcpIcmpError
#print axioms tellsCall_takeAbandoned
#print axioms tellsCall_removeTcp_refused
#print axioms tellsCall_releaseTcp_refused
#print axioms tellsCall_abortTcp_refused
#print axioms tellsCall_setTcpOptions

end StackAccept
