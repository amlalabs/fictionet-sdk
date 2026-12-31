import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Accept.TcpConnectRefused
import StackProofs.Top.Accept.TellsOpens
import StackProofs.Top.Glue.PathWaits6
import StackProofs.Top.Glue.PollNetTraceSaw
import TcpLayer.Top.Calls.OpenedNames
import StackProofs.Top.Accept.TellsOne

/-! # An active OPEN on TCP's record goes to a host that can be reached

`connect` opens to no address of "this network", no loopback address, no group (RFC 1122 3.2.1.3 (b) and (g)) and no port 0. So
no active OPEN on TCP's log names one (`OpensAway`), and every call keeps that (`OpensAway.step`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {call : PublicCall p before after} {o : Offsets} {s : Settings} {n : Nat} {r more : Records} {items : List UdpItem}
  {g told : Program}

/-- Each active OPEN on TCP's log is to an address and a port that `connect` lets pass. -/
def OpensAway (r : Records) : Prop :=
  ∀ id, ∀ x ∈ subLog id (toHostLog (TcpLayerTopJoin.project r.tcpLog)), ∀ port remote t here b route,
    x.opens = some (.active port remote) → x.ev = .entry (.user t (.openActive here b route)) →
      ∃ a, remote.address = tcpToAddr a ∧ sockets.tcp_calls.bad_remote a = ok false ∧ remote.port ≠ 0

/-- Over IPv4, such an address is of a host outside. -/
theorem away4_of_good {octets : Std.Array U8 4#usize} (good : sockets.tcp_calls.bad_remote (.V4 octets) = ok false) :
    Away4 (core.num.U32.from_be_bytes octets) := by
  simp only [sockets.tcp_calls.bad_remote, lift, Std.bind_ok, Result.ok.injEq, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at good
  generalize core.num.U32.from_be_bytes octets = a at good ⊢
  have good : ¬ a.val < 16777216 ∧ (¬ 2130706432 ≤ a.val ∨ ¬ a.val < 2147483648) := by scalar_tac
  unfold Away4
  omega

/-- So over IPv6. -/
theorem away6_of_good {octets : Std.Array U8 16#usize} (good : sockets.tcp_calls.bad_remote (.V6 octets) = ok false) :
    Away6 (core.num.U128.from_be_bytes octets) := by
  simp only [sockets.tcp_calls.bad_remote, lift, Std.bind_ok, Result.ok.injEq, Bool.or_eq_false_iff,
    decide_eq_false_iff_not] at good
  generalize core.num.U128.from_be_bytes octets = a at good ⊢
  have good : ¬ a.val ≤ 1 ∧ ¬ 338953138925153547590470800371487866880 ≤ a.val := by scalar_tac
  unfold Away6
  omega

theorem OpensAway.start : OpensAway {} := fun _ _ inside => nomatch inside

/-- A call has its host calls on TCP's record, each with its answer right behind it, or none. -/
private theorem answered_or_none {step : Step} (saw : call.Saw m next seen) (shown : StepOf call step)
    (tells : TellsOne o s r (recordsSeen seen items) g told step) :
    TcpTop.CallsAnswered (recordsSeen seen items).tcpEvents ∨ userCalls (recordsSeen seen items).tcpEvents = [] := by
  have told_ := tells.1
  rw [shown.said] at told_
  cases saw with
  | nothing | receiveLimit => exact .inr rfl
  | tcp _ calls _ steps _ _ _ _ _ ran =>
    exact .inl ((congrArg Records.tcpEvents (recordsSeen_tcpRanSeen (p := p) steps calls)) ▸ ran.1.answered)
  | poll _ polls => exact .inr (by cases call <;> first | exact told_ | cases polls)
  | taken => exact .inr told_
  | udp _ _ _ named | setting _ _ _ _ named | made _ _ _ _ named =>
    exact .inr (by cases call <;> first | exact told_ | exact (named : False).elim)

/-- **Every call keeps it.** -/
theorem OpensAway.step {step : Step} (away : OpensAway r) (reached : PublicReached p before m) (records : RecordsOf n m r)
    (saw : call.Saw m next seen) (base : next.base = m.base) (reached' : PublicReached p after next)
    (records' : RecordsOf n next (r.and (recordsSeen seen items))) (shown : StepOf call step)
    (tells : TellsOne o s r (recordsSeen seen items) g told step) :
    OpensAway (r.and (recordsSeen seen items)) := by
  intro id x inside port remote t here b route opens is
  change x ∈ subLog id (toHostLog (TcpLayerTopJoin.project (r.tcpLog ++ (recordsSeen seen items).tcpLog))) at inside
  rw [TcpLayerTopJoin.project_append, TcpLayerTopJoin.subLog_hostLog_append] at inside
  rcases List.mem_append.mp inside with old | new
  · exact away id x old port remote t here b route opens is
  have rel := reached.tcp.1
  have rel' := reached'.tcp.1
  rw [← records.tcpLog, ← records.tcpEvents] at rel
  rw [base, ← records'.tcpLog, ← records'.tcpEvents] at rel'
  obtain ⟨_, _, _⟩ := x
  cases is
  have answered := (answered_or_none saw shown tells).resolve_right fun none_ =>
    TcpTop.TcpRel.unopened_of_no_call rel rel' (no_call_of_userCalls none_) id ⟨_, new, rfl⟩
  obtain ⟨_, _, _, _, _, a, rp, _, _, _, crossed, -, -, names⟩ :=
    TcpTop.TcpRel.active_entry_crossed rel rel' answered new
  obtain rfl := names _ _ opens
  refine ⟨a, rfl, ?_⟩
  obtain ⟨_, _, _, _, _, _, connect, is⟩ | ⟨_, _, -, -, _, _, is, -⟩ := TellsTcp.opens tells.1 (by
    rw [crossed, userCalls_append_of_start (by rintro _ ⟨⟩)]
    exact List.mem_append_right _ (List.mem_cons_self ..)) <;> cases is
  rw [shown.said] at connect
  cases call <;> cases connect
  rename_i ran
  obtain ⟨_, chosen⟩ : ∃ ends, sockets.tcp_calls.active_ends p.link.mem p.ip.mem before.ifaceState.cx before.ifaceState.stack _ _ = ok (.Ok ends) := by
    cases StackEffect.tcpSockets_connect_ran (StackEffect.tcp_view_connect _ ▸ ran) with
    | asked _ _ _ chosen => exact ⟨_, chosen⟩
  obtain ⟨port_, good⟩ := active_ends_pair chosen
  exact ⟨good, fun zero => port_ (UScalar.eq_of_val_eq
      (by simpa [Nat.mod_eq_of_lt (UScalar.hBounds (_ : U16))] using congrArg UInt16.toNat zero))⟩

#print axioms OpensAway.step

end StackAccept
