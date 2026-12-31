import StackProofs.Top.Accept.TcpConnectEnds
import StackProofs.Top.Glue.PollTcpEphemeralTries
import StackProofs.Top.Glue.PollTcpListenHeld
import TcpLayer.Top.Calls.NetworkOf

/-! # `connect` whose active OPEN the host refused

`active_ends` chose ends a connection may have (`mayConnect_of_active_ends`), so the host refused for one of the causes of
`Asks.open_active_refused`. Each one is `InvalidState` to the program. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {im : IpMemory} {stack : stackOn! lm im}

open StackGlue.Poll
open TcpLayerTopJoin (LayerEvSettle)

variable {cx : iface.context.Context} {remote : addresses.Endpoint} {from_ : sockets.ListenEndpoint}
  {source : addresses.Address} {drawn : Bool} {mtu : U32}

/-- The last test of `active_ends` let these ends pass. -/
theorem active_ends_pair (run : sockets.tcp_calls.active_ends lm.mem im.mem cx stack remote from_ = ok (.Ok (source, drawn))) :
    remote.port ≠ 0#u16 ∧ sockets.tcp_calls.bad_remote remote.address = ok false := by
  simp only [sockets.tcp_calls.active_ends, lift, Std.bind_ok] at run
  repeat' first
    | (simp only [Result.ok.injEq] at run; grind)
    | split at run
    | obtain ⟨_, _, run⟩ := Library.bind_ok_inv run

theorem mayConnect_of_active_ends (device : cx.device_ip_mtu = mtu)
    (run : sockets.tcp_calls.active_ends lm.mem im.mem cx stack remote from_ = ok (.Ok (source, drawn))) :
    ∃ net, MayConnect mtu source remote net := by
  obtain ⟨port, good⟩ := active_ends_pair run
  have family := (active_ends_chosen run).2.1
  have wide a (there : remote.address = .V6 a) : TcpProtoSpec.HostCalls.tcpV6Device mtu :=
    .inr (device ▸ tcp_active_ends_v6 run a there)
  obtain ⟨there | there, _⟩ := remote <;> rcases source with here | here <;> simp only [isV6, reduceCtorEq] at family <;>
    simp only [sockets.tcp_calls.bad_remote, lift, Std.bind_ok, Result.ok.injEq, Bool.or_eq_false_iff] at good
  · have some_ : core.num.U32.from_be_bytes there ≠ 0#u32 := fun zero => by simp [zero] at good
    refine ⟨_, TcpTop.network_of_v4 here there, port, ?_, ?_, wide⟩ <;>
      simp only [TcpEffect.unspecifiedRemote, TcpEffect.invalidRemote, some_, decide_false, good, Bool.or_false]
  · have some_ : core.num.U128.from_be_bytes there ≠ 0#u128 := fun zero => by simp [zero] at good
    refine ⟨_, TcpTop.network_of_v6 here there, port, ?_, ?_, wide⟩ <;>
      simp only [TcpEffect.unspecifiedRemote, TcpEffect.invalidRemote, some_, decide_false, good]

variable {p : PublicProfile} {ts next : p.TcpTable} {config : TcpProtoSpec.HostCalls.TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {log : List TcpLayerTopJoin.TcpSettleEv}
  {events : List LayerEvSettle} {handle : sockets.TcpHandle} {nm : fictionet_interface_streams.tcp.TcpName}
  {i i' : ifaceOn! p.link p.ip}
  {given : U64} {state : fictionet_layer_tcp.conn.State} {seen : sockets.tcp.State} {e : sockets.tcp.ConnectError}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

theorem tcp_connect_refused (device : i.cx.device_ip_mtu = mtu)
    (rel : TcpTop.TcpRel TcpMem p.storage.tcpLayer config key cookieKey mtu (tcpAtMtu ts.host mtu) log events)
    (row : sockets.tcp.TcpSockets.row_of p.tcp ts handle = ok (.Ok nm.row))
    (stands : TcpTop.RowStands TcpMem ts.host given nm state)
    (read : sockets.tcp.TcpSockets.state_at p.tcp ts nm.row = ok seen) (opens : StackEffect.tcpConnectFrom seen = true)
    (chosen : sockets.tcp_calls.active_ends p.link.mem p.ip.mem i.cx i.stack remote from_ = ok (.Ok (source, drawn)))
    (run : sockets.tcp_calls.TcpSockets.connect p.tcp p.link.mem p.ip.mem ts handle i remote from_ = ok (.Err e, next, i')) :
    e = .InvalidState ∧ drawn = decide (from_.port = 0#u16) ∧
      (TcpTop.Bare TcpMem next.host nm ∨ given = core.num.U64.MAX ∨ ∃ net, fictionet_layer_tcp.network_of source remote.address = ok (some net) ∧
        ((∀ port : U16, (if drawn then Ephemeral port else port = from_.port) →
            TcpTop.EndsInUse p.storage.tcpLayer next.host nm.row ⟨net, port, remote.port⟩) ∨
          ∃ port : U16, (if drawn then Ephemeral port else port = from_.port) ∧
            TcpTop.ResetsHeld p.storage.tcpLayer next.host nm ⟨net, port, remote.port⟩)) := by
  generalize said : core.result.Result.Err e = answer at run
  cases StackEffect.tcpSockets_connect_ran run with
  | stale none_ => cases Library.ok_inj (none_.symm.trans row)
  | busy row' read' past =>
    cases Library.ok_inj (row'.symm.trans row)
    cases Library.ok_inj (read'.symm.trans read)
    cases past.symm.trans opens
  | ends _ _ _ none_ => cases Library.ok_inj (none_.symm.trans chosen)
  | @asked _ _ _ _ context port mid host opened _ _ _ row' read' _ chosen' port_ aborted wide open_ ended =>
    cases Library.ok_inj (row'.symm.trans row)
    cases Library.ok_inj (read'.symm.trans read)
    cases Library.ok_inj (chosen'.symm.trans chosen)
    cases Library.ok_inj wide
    obtain ⟨net, may⟩ := mayConnect_of_active_ends device chosen
    have set : context.device_ip_mtu = mtu := (tcp_connect_keeps_device_mtu run).trans device
    have asks : Asks p.storage.tcpLayer config key cookieKey mtu given nm
        { mid with host := { mid.host with device_mtu := context.device_ip_mtu } } := by
      obtain ⟨_, held, slot, -, -, is⟩ := id stands
      obtain rfl := Library.ok_inj (read.symm.trans (tcp_state_at slot.choose_spec.2.2))
      rw [is] at aborted opens
      split at aborted
      next aborts =>
        obtain ⟨_, -, ran⟩ := tcp_abort_before_open_calls (laws := p.storage.tcpLayer) (mtu := mtu)
          (opens := fun _ => True) p.storage.tcpLayer.rows aborted
        obtain ⟨_, there⟩ := ran.1.related rel
        have closed := tcp_abort_before_open_left p.storage.tcpLayer stands
          (fun closed => by rw [closed] at aborts; cases aborts) aborted
        exact ⟨⟨_, _, there⟩, set, closed⟩
      next quiet =>
        cases Library.ok_inj aborted
        obtain rfl : state = .Closed := by cases state <;> first | rfl | exact absurd rfl quiet | cases opens
        exact ⟨⟨_, _, rel⟩, set, stands⟩
    have drew : drawn = decide (from_.port = 0#u16) ∧ (drawn = true → Ephemeral port) ∧
        (drawn = false → port = from_.port) := by
      refine ⟨(active_ends_chosen chosen).2.2, ?_⟩
      rcases StackEffect.tcpConnectPort_ran port_ with ⟨rfl, rfl, -⟩ | ⟨rfl, drew⟩
      · exact ⟨nofun, fun _ => rfl⟩
      · exact ⟨fun _ => draw_port_ephemeral drew, nofun⟩
    cases opened with
    | Ok _ => cases said.trans ended.1
    | Err why =>
      obtain ⟨is, rfl⟩ := ended
      cases said.trans is
      have localPort : port ≠ 0#u16 := by
        cases drawn with
        | true => exact port_ne_zero (drew.2.1 rfl)
        | false => rw [drew.2.2 rfl]; exact of_decide_eq_false drew.1.symm
      have cause := asks.open_active_refused may localPort drew.2.1 open_
      have asked (other : U16) : (if drawn then Ephemeral other else other = from_.port) ↔
          if drawn then 49152 ≤ other.val else other = port := by
        cases drawn with
        | true => exact .rfl
        | false => rw [drew.2.2 rfl]; exact .rfl
      refine ⟨by rcases cause with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl, drew.1, ?_⟩
      simp only [asked]
      rcases cause with ⟨-, taken⟩ | ⟨-, bare | last | held⟩
      · exact .inr (.inr ⟨net, may.addresses, .inl taken⟩)
      · exact .inl bare
      · exact .inr (.inl last)
      · exact .inr (.inr ⟨net, may.addresses, .inr held⟩)

#print axioms mayConnect_of_active_ends
#print axioms tcp_connect_refused

end StackAccept
