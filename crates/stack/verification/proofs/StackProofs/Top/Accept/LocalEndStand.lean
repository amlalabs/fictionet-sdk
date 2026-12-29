import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.AddressesShown
import StackProofs.Top.Accept.CommitsAsked
import StackProofs.Top.Accept.TcpConnectEnds
import StackProofs.Top.Glue.PollAddressesHeld
import StackProofs.Top.Accept.OpensAway

/-! # Specified local addresses on TCP's record and IP's commits

Every active OPEN on TCP's record has a specified local address (`OpensLocal`), and no configuration
committed on IP's log configures the unspecified IPv6 address `::` (`CommitsNonZero6`). Both hold at
start and are kept by every public call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {im : IpMemory} {stack : stackOn! lm im}

open StackGlue.Poll

/-- An address that `udp_calls.unspecified` answers false for is not unspecified. -/
private theorem not_unspecified_of_run {a : addresses.Address} (run : sockets.udp_calls.unspecified a = ok false) :
    ¬ Unspecified a := by
  unfold sockets.udp_calls.unspecified at run
  cases a <;>
  · simp only [lift, Std.bind_ok] at run
    have nz := of_decide_eq_false (Library.ok_inj run)
    intro zero
    exact nz (UScalar.eq_of_val_eq zero)

/-- Every address held by a valid interface context is specified. -/
theorem not_unspecified_of_holdsNow {cx : iface.context.Context} (held : AddressesHeld cx) {a : addresses.Address}
    (holds : HoldsNow cx.addressing a) : ¬ Unspecified a := by
  cases a with
  | V4 octets =>
    obtain ⟨_, mem, eq⟩ := holds
    obtain ⟨c, here, rfl⟩ := List.mem_map.mp mem
    intro zero
    have cval : c.address.val = 0 := eq.trans zero
    exact held.valid c here (.inr (.inl (by rw [cval]; rfl)))
  | V6 octets =>
    obtain ⟨_, mem, eq⟩ := holds
    obtain ⟨c, here, rfl⟩ := List.mem_map.mp mem
    intro zero
    have cval : c.address.val = 0 := eq.trans zero
    exact held.valid6 c here (.inr (.inl (by rw [cval]; exact Nat.zero_le 1)))

/-- When `active_ends` accepts a named local address, that address passed `unspecified = false`. -/
private theorem active_ends_named_not_unspecified {cx : iface.context.Context} {remote : addresses.Endpoint}
    {from_ : sockets.ListenEndpoint} {source : addresses.Address} {drawn : Bool} {a : addresses.Address}
    (run : sockets.tcp_calls.active_ends lm.mem im.mem cx stack remote from_ = ok (.Ok (source, drawn)))
    (asked : from_.address = some a) : sockets.udp_calls.unspecified a = ok false := by
  simp only [sockets.tcp_calls.active_ends, lift, Std.bind_ok, asked] at run
  repeat' first
    | (simp only [Result.ok.injEq] at run; grind)
    | split at run
    | obtain ⟨_, _, run⟩ := Library.bind_ok_inv run

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {call : PublicCall p before after}
  {o : Offsets} {s : Settings} {n : Nat} {r more : Records} {items : List UdpItem}
  {g told : Program}

/-- Each active OPEN on TCP's record has a specified local address. -/
def OpensLocal (r : Records) : Prop :=
  ∀ id, ∀ x ∈ subLog id (toHostLog (TcpLayerTopJoin.project r.tcpLog)), ∀ port remote t here b route,
    x.opens = some (.active port remote) → x.ev = .entry (.user t (.openActive (some here) b route)) →
      ∃ a, here = tcpToAddr a ∧ ¬ Unspecified a

theorem OpensLocal.start : OpensLocal {} := fun _ _ inside => nomatch inside

private def NoDialLocal (call : UserCall) : Prop :=
  ∀ row la lp ra rp nm, call ≠ .opened (.OpenActive row la lp ra rp) nm

private theorem AroundOpen.no_dial_local {old new : Option fictionet_interface_streams.tcp.TcpName}
    {call : UserCall} (around : AroundOpen old new call) : NoDialLocal call := by
  rintro _ _ _ _ _ _ rfl; exact around

private theorem Refusals.no_dial_local {calls : List UserCall} (refused : Refusals calls) :
    ∀ c ∈ calls, NoDialLocal c := by
  intro c inside _ _ _ _ _ _ is
  obtain ⟨_, _, rfl⟩ := refused c inside
  cases is

private theorem Ends.no_dial_local {calls : List UserCall}
    {nm : Option fictionet_interface_streams.tcp.TcpName}
    (ends_ : Ends o s r calls nm .aborted) : ∀ c ∈ calls, NoDialLocal c := by
  unfold Ends at ends_
  split at ends_
  · exact ends_.no_dial_local
  · rcases ends_ with rfl | ⟨refused, -⟩
    · simp [NoDialLocal]
    · exact refused.no_dial_local

private theorem SendsOf.no_dial_local {calls : List UserCall} {nm octets}
    (sends : SendsOf calls nm octets) : ∀ c ∈ calls, NoDialLocal c := by
  obtain ⟨_, rfl, -⟩ := sends; simp [NoDialLocal]

private theorem ReceivesOf.no_dial_local {calls : List UserCall} {nm octets}
    (receives : ReceivesOf calls nm octets) : ∀ c ∈ calls, NoDialLocal c := by
  obtain ⟨_, rfl, -⟩ := receives; simp [NoDialLocal]

private theorem OpensOnce.no_dial_local {calls : List UserCall} {old call nm at_}
    (once : OpensOnce calls old call nm) (listens : ListensAt at_ call) :
    ∀ c ∈ calls, NoDialLocal c := by
  rintro c inside row la lp ra rp nm' rfl
  obtain ⟨-, _, _, is, -⟩ := listens
  cases is.symm.trans (once.eq_of_mem inside).1

private theorem NextRow.no_dial_local {calls : List UserCall} {listener kept}
    (next : NextRow calls g told s r listener kept) : ∀ c ∈ calls, NoDialLocal c := by
  rcases next with ⟨-, refused, -⟩ | ⟨_, -, -, -, _, _, once, listens, -⟩
  · exact refused.no_dial_local
  · exact once.no_dial_local listens

private theorem Tells.connects_local {step : Step} (tells : Tells o s r more g told step)
    {row la lp ra rp nm}
    (opened : .opened (.OpenActive row la lp ra rp) nm ∈ userCalls more.tcpEvents) :
    ∃ h remote from_, step.call = .tcpConnect h remote from_ (.Ok ()) ∧
      (match from_.address with | some a => la = a | none => HoldsNow step.addressing la) := by
  obtain ⟨tcp, -, -⟩ := tells
  by_contra no
  refine (?_ : ∀ c ∈ userCalls more.tcpEvents, NoDialLocal c) _ opened _ _ _ _ _ _ rfl
  generalize step.call = call at tcp no
  cases call
  case tcpConnect h remote from_ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, _, _, once, connects, -, ⟨_, rfl⟩, -⟩ := tcp
      cases (once.eq_of_mem opened).1
      obtain ⟨_, _, _, sameCall, fromSource, -⟩ := connects
      cases sameCall
      exact (no ⟨h, remote, from_, rfl, fromSource⟩).elim
    · exact fun c inside => (tcp.1 c inside).no_dial_local
  case tcpAccept listener answer _ =>
    rcases answer with (_ | _) | _
    · obtain ⟨-, -, next⟩ := tcp
      split at next
      · exact next.no_dial_local
      · rcases next.2 with ⟨none_, -⟩ | ⟨_, _, once, listens, -⟩
        · simp [none_]
        · exact once.no_dial_local listens
    · exact tcp.2.2.2.1.no_dial_local
    · exact fun c inside => (tcp.1 c inside).no_dial_local
  case tcpListen _ _ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, once, listens, -⟩ := tcp
      exact once.no_dial_local listens
    · exact fun c inside => (tcp.1 c inside).no_dial_local
  case other | routesApplied =>
    change userCalls more.tcpEvents = [] at tcp
    simp [tcp]
  all_goals
    rename_i answer
    cases answer <;> dsimp only [TellsTcp] at tcp <;>
      grind [NoDialLocal, → Refusals.no_dial_local, → Ends.no_dial_local,
        → SendsOf.no_dial_local, → ReceivesOf.no_dial_local]

private theorem answered_or_none_local {step : Step} (saw : call.Saw m next seen)
    (shown : StepOf call step) (tells : Tells o s r (recordsSeen seen items) g told step) :
    TcpTop.CallsAnswered (recordsSeen seen items).tcpEvents ∨
      userCalls (recordsSeen seen items).tcpEvents = [] := by
  have told_ := tells.1
  rw [shown.said] at told_
  cases saw with
  | nothing | receiveLimit => exact .inr rfl
  | tcp _ calls _ steps _ _ _ _ ran =>
    exact .inl ((congrArg Records.tcpEvents (recordsSeen_tcpRanSeen (p := p) steps calls)) ▸ ran.1.answered)
  | taken => exact .inr told_
  | poll _ polls => exact .inr (by cases call <;> first | exact told_ | cases polls)
  | udp _ _ _ named | setting _ _ _ _ named | made _ _ _ _ named =>
    exact .inr (by cases call <;> first | exact told_ | exact (named : False).elim)

/-- **Every public call keeps `OpensLocal`.** -/
theorem OpensLocal.step {step : Step} (local_ : OpensLocal r) (reached : PublicReached p before m)
    (records : RecordsOf n m r) (saw : call.Saw m next seen) (base : next.base = m.base)
    (reached' : PublicReached p after next)
    (records' : RecordsOf n next (r.and (recordsSeen seen items))) (shown : StepOf call step)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) :
    OpensLocal (r.and (recordsSeen seen items)) := by
  intro id x inside port remote t here b route opens is
  change x ∈ subLog id (toHostLog (TcpLayerTopJoin.project (r.tcpLog ++ (recordsSeen seen items).tcpLog))) at inside
  rw [TcpLayerTopJoin.project_append, TcpLayerTopJoin.subLog_hostLog_append] at inside
  rcases List.mem_append.mp inside with old | new
  · exact local_ id x old port remote t here b route opens is
  have rel := reached.tcp.1
  have rel' := reached'.tcp.1
  rw [← records.tcpLog, ← records.tcpEvents] at rel
  rw [base, ← records'.tcpLog, ← records'.tcpEvents] at rel'
  obtain ⟨_, _, _⟩ := x
  cases is
  have answered := (answered_or_none_local saw shown tells).resolve_right fun none_ =>
    TcpTop.TcpRel.unopened_of_no_call rel rel' (no_call_of_userCalls none_) id ⟨_, new, rfl⟩
  obtain ⟨_, _, _, la, _, _, _, _, _, _, crossed, -, localEq, -⟩ :=
    TcpTop.TcpRel.active_entry_crossed rel rel' answered new
  refine ⟨la, Option.some.inj localEq, ?_⟩
  obtain ⟨_, _, from_, connect, fromSource⟩ := tells.connects_local (by
    rw [crossed, userCalls_append_of_start (by rintro _ ⟨⟩)]
    exact List.mem_append_right _ (List.mem_cons_self ..))
  cases asked : from_.address with
  | none =>
    rw [asked, shown.addressing_eq] at fromSource
    exact not_unspecified_of_holdsNow reached'.lower.held.context fromSource
  | some a =>
    rw [asked] at fromSource
    subst fromSource
    rw [shown.said] at connect
    cases call <;> cases connect
    rename_i ran
    obtain ⟨_, chosen⟩ : ∃ ends, sockets.tcp_calls.active_ends p.link.mem p.ip.mem before.ifaceState.cx before.ifaceState.stack _ _ = ok (.Ok ends) := by
      cases StackEffect.tcpSockets_connect_ran (StackEffect.tcp_view_connect _ ▸ ran) with
      | asked _ _ _ chosen => exact ⟨_, chosen⟩
    exact not_unspecified_of_run (active_ends_named_not_unspecified chosen asked)

/-- No configuration committed on IP's log configures the unspecified IPv6 address `::`. -/
def CommitsNonZero6 (m : PublicModel p) : Prop :=
  ∀ change, .evolved (.commit change) ∈ m.ipLog →
    ∀ entry ∈ change.six.configured, entry.cidr.1 ≠ FictionetSpec.Ip.natBytes 16 0

theorem CommitsNonZero6.start {start : PublicNetStart p before} (made : p.InitialModel start m) :
    CommitsNonZero6 m := by
  intro change here
  rw [made.ipLog] at here
  cases here

/-- **Every public call keeps `CommitsNonZero6`.** -/
theorem CommitsNonZero6.step {step : Step} (before6 : CommitsNonZero6 m)
    (reached : PublicReached p before m) (there : PublicReached p after next)
    (follows : m.Follows seen next) (saw : call.Saw m next seen) (shown : StepOf call step) :
    CommitsNonZero6 next := by
  intro change here entry inCfg
  rw [follows.ipLog] at here
  rcases List.mem_append.mp here with old | new
  · exact before6 change old entry inCfg
  · have cfg := (commits_asked reached saw shown change new).configured6
    have inMap : entry.cidr ∈ change.six.configured.map (·.cidr) := List.mem_map_of_mem inCfg
    rw [cfg, shown.addressing_eq] at inMap
    obtain ⟨c, inTake, eqCidr⟩ := List.mem_map.mp inMap
    intro zero
    have eqBytes : FictionetSpec.Ip.natBytes 16 c.address.val = FictionetSpec.Ip.natBytes 16 0 :=
      (congrArg Prod.fst eqCidr).trans zero
    have cZero : c.address.val = 0 :=
      IpLayerWire.natBytes16_inj c.address.val 0 c.address.hBounds (Nat.two_pow_pos 128) eqBytes
    exact there.lower.held.context.valid6 c inTake (.inr (.inl (by rw [cZero]; exact Nat.zero_le 1)))

end StackAccept
