import StackProofs.Top.Glue.PollTcpOpenHeld
import StackProofs.Top.Glue.PollTcpTableRanConnect

/-! # `open_active` the host refused, on a CLOSED row

It answers "connection already exists" where the ends are in use (`TcpTop.EndsInUse`): with the port asked for, or,
where the port is drawn, with every ephemeral one, for `retry_ephemeral` tries them all. Else the row
has no memory, or no name is left, or the resets that leave before the SYN have no place. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpError TcpName)
open StackEffect (activeOpen EphemeralTries)
open TcpLayerTopJoin (LayerEvSettle)

set_option autoImplicit false

namespace StackGlue.Poll

theorem next_ephemeral_val {port next : U16} (first : 49152 ≤ port.val)
    (run : sockets.tcp.next_ephemeral port = ok next) : next.val = 49152 + (port.val - 49152 + 1) % 16384 := by
  have least : fictionet_layer_tcp.user.EPHEMERAL_FIRST.val = 49152 := by
    unfold fictionet_layer_tcp.user.EPHEMERAL_FIRST; rfl
  have most : core.num.U16.MAX.val = 65535 := by simp [core.num.U16.MAX, U16.rMax]
  have bound : port.val < 65536 := port.hBounds
  unfold sockets.tcp.next_ephemeral at run
  split at run
  · next past =>
    obtain rfl := Library.ok_inj run
    simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv, least] at past
    have is : port.val = 65535 := (congrArg (·.val) (past.resolve_right (by omega))).trans most
    rw [least, is]
  · next other =>
    have below : port.val ≠ 65535 := fun is => other (by simp [UScalar.eq_of_val_eq (is.trans most.symm)])
    obtain ⟨_, sum, value⟩ := Library.ok_of_spec (U16.add_spec (x := port) (y := 1#u16) (by scalar_tac))
    obtain rfl := Library.ok_inj (sum.symm.trans run)
    rw [value]
    scalar_tac

/-- The ports after `first` are the next one and those after it. -/
private theorem port_after_next {first next port more : Nat} (one : next = 49152 + (first - 49152 + 1) % 16384)
    (value : port = 49152 + (first - 49152 + more + 1) % 16384) :
    port = next ∨ ∃ less, more = less + 1 ∧ port = 49152 + (next - 49152 + less + 1) % 16384 := by
  rcases Nat.eq_zero_or_pos more with rfl | some_
  · rw [Nat.add_zero (first - 49152)] at value
    exact .inl (value.trans one.symm)
  · refine .inr ⟨more - 1, by omega, ?_⟩
    rw [value, one, Nat.add_sub_cancel_left, Nat.add_assoc (_ % _), Nat.mod_add_mod]
    exact congrArg (49152 + · % 16384) (by omega)

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {mtu : U32} {ts next : sockets.tcp.TcpSockets TM TE B G C O} {log : List TcpLayerTopJoin.TcpSettleEv}
  {events : List LayerEvSettle} {nm : TcpName} {ends : sockets.tcp_calls.Active} {e : TcpError}
  {net : fictionet_proto_tcp.segment.Network} {issued : U64}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- A connection may go from `source` to `remote`, on a device with the MTU `mtu`, and these are its addresses. -/
structure MayConnect (mtu : U32) (source : addresses.Address) (remote : addresses.Endpoint)
    (net : fictionet_proto_tcp.segment.Network) : Prop where
  addresses : fictionet_layer_tcp.network_of source remote.address = ok (some net)
  port : remote.port ≠ 0#u16
  specified : TcpEffect.unspecifiedRemote net = false
  valid : TcpEffect.invalidRemote net = false
  wide : ∀ a, remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu

/-- A table that asks the host for an active open of the CLOSED row of `nm`. -/
structure Asks (laws : TcpLayerTopInv.TcpStorageLaws TcpMem) (config : TcpProtoSpec.HostCalls.TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (mtu : U32) (issued : U64)
    (nm : TcpName) (ts : sockets.tcp.TcpSockets TM TE B G C O) : Prop where
  rel : ∃ log events, TcpTop.TcpRel TcpMem laws config key cookieKey mtu (tcpAtMtu ts.host mtu) log events
  set : ts.host.device_mtu = mtu
  closed : TcpTop.RowStands TcpMem ts.host issued nm .Closed

theorem port_ne_zero {port : U16} (wide : 49152 ≤ port.val) : port ≠ 0#u16 := by
  rintro rfl
  exact absurd wide (by decide)

theorem Asks.refused (asks : Asks laws config key cookieKey mtu issued nm ts)
    (may : MayConnect mtu ends.local.address ends.remote net) (localPort : ends.local.port ≠ 0#u16)
    (run : sockets.tcp_calls.TcpSockets.open_active_once tcp ts nm.row ends = ok (.Err e, next)) :
    Asks laws config key cookieKey mtu issued nm next ∧ TcpTop.OpenKeeps TcpMem ts.host next.host ∧
      (e = .ConnectionAlreadyExists ∧ TcpTop.EndsInUse laws next.host nm.row ⟨net, ends.local.port, ends.remote.port⟩ ∨
        e = .InsufficientResources ∧ (TcpTop.Bare TcpMem next.host nm ∨ issued = core.num.U64.MAX ∨
          TcpTop.ResetsHeld laws next.host nm ⟨net, ends.local.port, ends.remote.port⟩)) := by
  obtain ⟨⟨_, _, rel⟩, set, closed⟩ := asks
  have runs (one : sockets.tcp.TcpSockets TM TE B G C O)
      (set' : one.host.device_mtu = ts.host.device_mtu ∨ one.host.device_mtu = mtu) :
      OpenRuns laws mtu (activeOpen nm.row ends) one := fun {host _} called => by
    have here := set'.elim (·.trans set) id
    have there : host.device_mtu = mtu := (tcp_host_call_keeps_mtu called).trans here
    refine ⟨?_, .of_open_active here may.wide trivial called⟩
    rwa [show tcpAtMtu one.host mtu = one.host by rw [← here], show tcpAtMtu host mtu = host by rw [← there]]
  obtain ⟨_, _, _, _, _, rel', first, second, last, none_⟩ := open_asked_refused rfl runs rel
    (StackEffect.tcpSockets_open_active_once_ran run)
  obtain ⟨_, -, ran⟩ := tcp_open_active_once_calls (laws := laws) (opens := fun _ => True) laws.rows trivial run set
    may.wide
  obtain ⟨_, there⟩ := ran.1.related rel
  refine ⟨⟨⟨_, _, there⟩, ran.ran.mtu_set set, (closed.of_keeps first).of_keeps second⟩, first.trans second, ?_⟩
  rcases TcpTop.open_active_refused rel' may.addresses ⟨may.port, may.specified, may.valid⟩ (closed.of_keeps first)
    none_ last with taken | ⟨is, busy⟩ | ⟨_, zero⟩
  · exact .inl (taken.imp_right fun taken => TcpTop.EndsInUse.of_keeps taken second)
  · exact .inr ⟨is, busy.imp (fun none_ => ((closed.of_keeps first).bare none_).of_keeps laws second)
      (.imp_right (·.of_keeps second))⟩
  · exact (localPort zero).elim

/-- After `tries` tries from the port of `ends`, the ports of the tries left are in use, or the row has no memory,
or no name is left, or the resets that leave before a SYN from one of them have no place. -/
theorem Asks.tries_refused {tries : U32} {answer} (asks : Asks laws config key cookieKey mtu issued nm ts)
    (may : MayConnect mtu ends.local.address ends.remote net) (first : 49152 ≤ ends.local.port.val)
    (ran : EphemeralTries tcp nm.row ts ends tries answer next) (refused : answer = .Err e) :
    TcpTop.OpenKeeps TcpMem ts.host next.host ∧
      (e = .ConnectionAlreadyExists ∧ (∀ port : U16, ∀ more, tries.val + more < 16384 →
          port.val = 49152 + (ends.local.port.val - 49152 + more + 1) % 16384 →
          TcpTop.EndsInUse laws next.host nm.row ⟨net, port, ends.remote.port⟩) ∨
        e = .InsufficientResources ∧ (TcpTop.Bare TcpMem next.host nm ∨ issued = core.num.U64.MAX ∨
          ∃ port : U16, 49152 ≤ port.val ∧ TcpTop.ResetsHeld laws next.host nm ⟨net, port, ends.remote.port⟩)) := by
  induction ran with
  | over counted done =>
    cases refused
    refine ⟨.refl _, .inl ⟨rfl, fun _ more inside => absurd ?_ done⟩⟩
    obtain ⟨_, is, value⟩ := tcp_ephemeral_count
    obtain rfl := Library.ok_inj (is.symm.trans counted)
    rw [UScalar.lt_equiv, value]
    omega
  | @last _ _ ends _ _ port _ _ _ _ drawn _ opened free =>
    subst refused
    have wide : 49152 ≤ port.val := by have := next_ephemeral_val first drawn; omega
    obtain ⟨-, kept, cause⟩ :=
      asks.refused (ends := { ends with «local» := { ends.local with port } }) may (port_ne_zero wide) opened
    rcases cause with ⟨rfl, -⟩ | ⟨is, last⟩
    · cases free
    · exact ⟨kept, .inr ⟨is, last.imp_right (.imp_right fun held => ⟨_, wide, held⟩)⟩⟩
  | @more ts mid _ ends tries _ port left _ _ _ drawn add opened _ ih =>
    have at_ := next_ephemeral_val first drawn
    have wide : 49152 ≤ port.val := by omega
    obtain ⟨asks, kept, cause⟩ :=
      asks.refused (ends := { ends with «local» := { ends.local with port } }) may (port_ne_zero wide) opened
    obtain ⟨later, found⟩ := ih asks may wide refused
    refine ⟨kept.trans later, found.imp_left fun ⟨is, all⟩ => ⟨is, fun other more inside value => ?_⟩⟩
    rcases port_after_next at_ value with same | ⟨less, rfl, later'⟩
    · obtain rfl : other = port := UScalar.eq_of_val_eq same
      exact TcpTop.EndsInUse.of_keeps (cause.resolve_right fun is => nomatch is.1).2 later
    · have step : left.val = tries.val + 1 := by
        obtain ⟨_, sum, value⟩ := Library.ok_of_spec (U32.add_spec (x := tries) (y := 1#u32) (by scalar_tac))
        obtain rfl := Library.ok_inj (sum.symm.trans add)
        simpa using value
      exact all other less (by omega) later'

/-- The ports of the ends are the one asked for, or, where it was drawn, every ephemeral one. -/
theorem Asks.open_active_refused {drawn : Bool} (asks : Asks laws config key cookieKey mtu issued nm ts)
    (may : MayConnect mtu ends.local.address ends.remote net) (localPort : ends.local.port ≠ 0#u16)
    (first : drawn = true → 49152 ≤ ends.local.port.val)
    (run : sockets.tcp_calls.TcpSockets.open_active tcp ts nm.row ends drawn = ok (.Err e, next)) :
    e = .ConnectionAlreadyExists ∧ (∀ port : U16, (if drawn then 49152 ≤ port.val else port = ends.local.port) →
        TcpTop.EndsInUse laws next.host nm.row ⟨net, port, ends.remote.port⟩) ∨
      e = .InsufficientResources ∧ (TcpTop.Bare TcpMem next.host nm ∨ issued = core.num.U64.MAX ∨
        ∃ port : U16, (if drawn then 49152 ≤ port.val else port = ends.local.port) ∧
          TcpTop.ResetsHeld laws next.host nm ⟨net, port, ends.remote.port⟩) := by
  obtain ⟨_, _, once, rest⟩ := StackEffect.tcpSockets_open_active_ran run
  rcases rest with ⟨no, rfl, rfl⟩ | ⟨rfl, rfl, tries⟩
  · refine (asks.refused may localPort once).2.2.imp (fun ⟨is, taken⟩ => ⟨is, fun port asked => ?_⟩) fun ⟨is, last⟩ =>
      ⟨is, last.imp_right (.imp_right fun held => ⟨_, ?_, held⟩)⟩
    · subst is
      cases drawn with
      | true => cases no
      | false => cases asked; exact taken
    · cases drawn with
      | true => exact first rfl
      | false => rfl
  · obtain ⟨asks, -, cause⟩ := asks.refused may localPort once
    obtain ⟨later, found⟩ := asks.tries_refused may (first rfl) tries rfl
    refine found.imp_left fun ⟨is, all⟩ => ⟨is, fun port ephemeral => ?_⟩
    have ephemeral : 49152 ≤ port.val := ephemeral
    have bound : port.val < 65536 := port.hBounds
    have start := first rfl
    have bound' : ends.local.port.val < 65536 := ends.local.port.hBounds
    refine all port ((port.val + 16384 - ends.local.port.val - 1) % 16384) ?_ ?_
    · have := Nat.mod_lt (port.val + 16384 - ends.local.port.val - 1) (show 0 < 16384 by decide)
      change 0 + _ < _
      omega
    · omega

#print axioms next_ephemeral_val
#print axioms Asks.refused
#print axioms Asks.tries_refused
#print axioms Asks.open_active_refused

end StackGlue.Poll
