import NetProofs.Lemmas.Calls.Live
import NetProofs.Top.Calls.BindUdpRow
import NetProofs.Top.OpenCalls
import StackProofs.Top.Glue.PollPublicUdpBoundStatus

/-! # What an open answers on a network a program reached

Clauses of `OpensMeet`, each with the clause's own text, for the calls that run: the three calls return, and the
socket `bind_udp` gives is new, open and bound where the program named. The other clauses are not here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

theorem listen_with_returns {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n : NetOf p} {at_ : T}
    {named : LocalEnd} {options : TcpOptions} (reached : Reached n) (converted : into.into at_ = ok named) :
    ∃ answer, nativeOpens.listenWith p into n at_ options = ok answer := by
  obtain ⟨dev, live⟩ := reached.live
  rw [native_runs_meet.listenWith, converted, Std.bind_ok]
  refine on_new_tcp_returns live fun made h minted _ live => ?_
  obtain ⟨answer, tcp, run⟩ := live.returns (.listen h minted (stackListenEndpoint named)) rfl trivial
  have left : Live (stateOf (withTcp made tcp) dev) := live.step (.listen h minted _ answer tcp run)
  have run : sockets.tcp_calls.TcpSockets.listen p.tcp made.sockets.tcp h (stackListenEndpoint named) =
    ok (answer, tcp) := run
  rw [run, Std.bind_ok]
  exact ⟨_, _, rfl, left⟩

/-- `connect` returns while the stream of ports has the octets of one draw, if it must draw. -/
private theorem connect_answers {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {remote : RemoteEnd} {named : LocalEnd}
    {options : TcpOptions}
    (reached : Reached n) (converted : toRemote.into to_ = ok remote) (convertedLocal : toLocal.into from_ = ok named)
    (ports : named.port = 0#u16 → PortsLeft n.iface.core.cx) : ∃ answer,
    nativeOpens.connectWith p toRemote toLocal n to_ from_ options = ok answer := by
  obtain ⟨dev, live⟩ := reached.live
  rw [native_runs_meet.connectWith, converted, Std.bind_ok, convertedLocal, Std.bind_ok]
  refine on_new_tcp_returns live fun made h minted same live => ?_
  obtain ⟨answer, tcp, cx, run⟩ := live.returns
    (.connect h minted (stackEndpoint remote) (stackListenEndpoint named)) rfl
    (fun zero => by change PortsLeft made.iface.core.cx; rw [same]; exact ports zero)
  have left : Live (stateOf { withTcp made tcp with iface := { core := { made.iface.core with cx } } } dev) :=
    live.step (.connect h minted _ _ answer tcp cx run)
  have run : sockets.tcp_calls.TcpSockets.connect p.tcp made.sockets.tcp h made.iface.core.cx made.iface.core.stack (stackEndpoint remote)
    (stackListenEndpoint named) = ok (answer, tcp, cx) := run
  rw [run, Std.bind_ok]
  exact ⟨_, _, rfl, left⟩

theorem connect_with_returns {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {remote : RemoteEnd} {named : LocalEnd}
    {options : TcpOptions}
    (reached : Reached n) (converted : toRemote.into to_ = ok remote) (convertedLocal : toLocal.into from_ = ok named)
    (ported : named.port ≠ 0#u16) : ∃ answer, nativeOpens.connectWith p toRemote toLocal n to_ from_ options = ok answer :=
  connect_answers reached converted convertedLocal fun zero => absurd zero ported

/-- `connect` returns when the program leaves the port to the stack. -/
theorem connect_with_draws_returns {p : PublicProfile} {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {n : NetOf p} {to_ : T} {from_ : S} {remote : RemoteEnd} {named : LocalEnd}
    {options : TcpOptions}
    (reached : ReachedInConnects n (2 ^ 68)) (converted : toRemote.into to_ = ok remote)
    (convertedLocal : toLocal.into from_ = ok named) :
    ∃ answer, nativeOpens.connectWith p toRemote toLocal n to_ from_ options = ok answer := by
  obtain ⟨dev, initial, ⟨start⟩, calls, few⟩ := reached
  exact connect_answers ⟨dev, initial, ⟨start⟩, ⟨calls⟩⟩ converted convertedLocal
    fun _ => public_net_ports_left start calls few

theorem bind_udp_with_returns {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n : NetOf p} {at_ : T}
    {named : LocalEnd} {options : UdpOptions} (addresses : AddressesSet p) (reached : Reached n)
    (converted : into.into at_ = ok named) :
    ∃ answer, nativeOpens.bindUdpWith p into n at_ options = ok answer := by
  obtain ⟨dev, live⟩ := reached.live
  rw [native_runs_meet.bindUdpWith, converted, Std.bind_ok]
  refine on_new_udp_returns live fun made h minted live => ?_
  obtain ⟨answer, next, run⟩ := live.returns (.bindUdp h minted (stackListenEndpoint named)) rfl addresses
  have left : Live (stateOf (withSockets made next) dev) := live.step (.bindUdp h minted _ answer next run)
  have run : iface.InterfaceOf.bind_udp p.tcp p.udp made.iface.core made.sockets h (stackListenEndpoint named) =
    ok (answer, next) := run
  rw [run, Std.bind_ok]
  exact ⟨_, _, rfl, left⟩

/-- A handle whose row was not in use named no socket: such a row has the tag 0. -/
private theorem no_udp {p : PublicProfile} {n : NetOf p} {dev : p.D} {m : PublicModel p} {h : sockets.UdpHandle}
    {entries : Slice sockets.UdpEntry} {old : sockets.UdpEntry} (reached : PublicReached p (stateOf n dev) m)
    (minted : h.tag ≠ 0#u64)
    (read : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref n.sockets.udp.entries = ok entries)
    (was : entries[UScalar.cast .Usize h.row]? = some old) (unnamed : old.state ≠ .Named) : NoUdp n h := by
  obtain ⟨held, readHeld, length, _, each⟩ := (udp_table_of reached).backing
  cases Library.ok_inj (readHeld.symm.trans read)
  have blank : old.tag = 0#u64 := by
    have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans was)).1
    have kind := each _ old (by rw [← length]; exact inside) was
    cases state : old.state with
    | Named => exact absurd state unnamed
    | Free => rw [state] at kind; exact kind.1
    | Leaving => rw [state] at kind; exact kind.1
  obtain ⟨looked, readLooked, found⟩ := udpSockets_lookup p.storage.udpEntries n.sockets.udp h
  cases Library.ok_inj (readLooked.symm.trans read)
  obtain ⟨answer, told, observed⟩ :=
    udpSockets_status_returns p.storage.udpEntries p.storage.udpLayer reached.udpQueuesRead h
  rcases found with ⟨refused, _⟩ | ⟨slot, entry, selected, place, there, tag⟩
  · cases observed with
    | stale => exact told
    | missing _ selected => cases Library.ok_inj (refused.symm.trans selected)
    | socket _ _ _ _ _ _ _ _ _ _ _ at_ => cases Library.ok_inj (refused.symm.trans at_.selected)
  · have same : (UScalar.cast .Usize h.row : Usize).val = slot.val := by rw [place]; scalar_tac
    rw [slice_getElem?_eq_val, same, there] at was
    cases was
    exact absurd (tag.symm.trans blank) minted

/-- "Binds a UDP socket": the handle is new, and it names an open socket on the port the program named, or on one
the stack drew, never 0, and on the address it named. -/
theorem bind_udp_with_binds {p : PublicProfile} {T : Type} {into : core.convert.Into T LocalEnd} {n left : NetOf p} {at_ : T}
    {named : LocalEnd} {socket : BoundSocket} {options : UdpOptions} (reached : Reached n)
    (converted : into.into at_ = ok named)
    (ran : nativeOpens.bindUdpWith p into n at_ options = ok (.Ok socket, left)) :
    options.hop_limit ≠ some 0#u8 ∧ NoUdp n socket.h ∧
    UdpIs left socket.h fun s => s.is_open = true ∧ s.endpoint.port ≠ 0#u16 ∧
      (named.port ≠ 0#u16 → s.endpoint.port = named.port) ∧
      (s.endpoint.address = (stackListenEndpoint named).address ∨
        s.endpoint.address = none ∧ ∃ a, (stackListenEndpoint named).address = some a ∧ Unspecified a) := by
  obtain ⟨dev, m, first, _⟩ := reached.live
  obtain ⟨⟨_, _, _, _, turned⟩, names⟩ := bind_udp_with_names first ran
  have fresh := no_udp first names.tag turned.read turned.was turned.unnamed
  obtain ⟨_, again, calls, made⟩ := bind_udp_with (dev := dev) ran
  cases Library.ok_inj (again.symm.trans converted)
  have found := names.found
  generalize after : stateOf left dev = last at calls made
  generalize took : (core.result.Result.Ok socket : core.result.Result _ _) = answer at made
  have sockets_eq : left.sockets = last.sockets := by rw [← after]; rfl
  unfold UdpIs
  rw [sockets_eq] at found ⊢
  cases made with
  | taken h minted next added kept changed last asked =>
    cases took
    obtain ⟨_, _, _, r2⟩ := public_call_steps (.addUdp _ next added) first
    obtain ⟨_, _, _, r3⟩ := public_call_steps (.setUdpOptions h minted options _ kept changed) r2
    obtain ⟨_, _, _, r4⟩ := public_call_steps (.bindUdp h minted _ _ last asked) r3
    obtain ⟨_, _, _, _, bind, rfl⟩ := public_bind_of_run asked
    obtain ⟨status, told, isOpen, nonzero, port, address⟩ := udp_bind_status r4 bind found
    have hops : options.hop_limit ≠ some 0#u8 := by
      cases (udp_set_options_of_run p.storage.udpEntries changed).1
      assumption
    exact ⟨hops, fresh, status, told, isOpen, nonzero, port, .inl address⟩
  | _ => cases took

#print axioms listen_with_returns
#print axioms connect_with_returns
#print axioms connect_with_draws_returns
#print axioms bind_udp_with_returns
#print axioms bind_udp_with_binds

end NetAccept
