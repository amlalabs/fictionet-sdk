import NetProofs.Lemmas.Calls.Base
import StackProofs.Lemmas.SameVec

/-! # The socket set of `set_of`: the constructor runs behind it

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open SameVec (thenOk)

set_option autoImplicit false

namespace NetCalls

/-- The UDP layer's settings of a new set: only the port key is not zero. -/
def udpHostOf (key : Std.Array U8 32#usize) : fictionet_layer_udp.memory.HostConfig :=
  { fictionet_layer_udp.memory.HostConfig.ZERO with ephemeral_key := key }

/-- The capacities of the sockets' buffers under `cfg`. -/
def capacitiesOf (cfg : sockets.layout.SocketConfig) : sockets.Capacities :=
  { tcp_receive := cfg.tcp.receive_bytes, tcp_send := cfg.tcp.send_bytes,
    udp_entries := cfg.udp.entries, udp_payload := cfg.udp.payload_bytes }

/-- A set `set_of` gave was made by `Tcp::new`, the cookie key installed when
there is one, `Udp::new` and `SocketSet::new`, on the memory and keys given. -/
theorem set_of_ok {p : PublicProfile} {cfg : sockets.layout.SocketConfig}
    {memory : fictionet_net.iface.build.SetMemory p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr}
    {keys : fictionet_net.iface.build.SetKeys} {set}
    (ran : fictionet_net.iface.build.set_of p.tcp p.udp cfg memory keys = ok (some set)) :
    ∃ tcpFresh tcpHost udp,
      fictionet_layer_tcp.Tcp.new p.tcp.fictionet_layer_tcpmemoryMemoryInst cfg.tcp
        { rows := memory.tcp_rows, owed := memory.tcp_owed } keys.isn.seed = ok (some tcpFresh) ∧
      TcpLayerTopStart.InstallsCookieKey p.tcp.fictionet_layer_tcpmemoryMemoryInst tcpFresh tcpHost
        (keys.cookie.map (·.seed)) ∧
      fictionet_layer_udp.Udp.new p.udp.fictionet_layer_udpmemoryMemoryInst cfg.udp (udpHostOf keys.udp_ports.seed)
        { rows := memory.udp_rows, addresses := memory.udp_addresses } = ok (some udp) ∧
      sockets.SocketSet.new p.tcp p.udp cfg.id (tcpHost, memory.tcp_entries) (udp, memory.udp_entries)
        (capacitiesOf cfg) = ok (.Ok set) := by
  simp only [fictionet_net.iface.build.set_of, entropy.IsnKey.into_key, entropy.UdpPortSource.into_key,
    Std.bind_ok] at ran
  obtain ⟨tcp, tcpNew, ran⟩ := Counted.bind_ok_inv ran
  cases tcp with
  | none => simp at ran
  | some tcpFresh =>
  obtain ⟨tcpHost, installed, ran⟩ := Counted.bind_ok_inv ran
  obtain ⟨udp, udpNew, ran⟩ := Counted.bind_ok_inv ran
  cases udp with
  | none => simp at ran
  | some udp =>
  obtain ⟨made, setNew, ran⟩ := Counted.bind_ok_inv ran
  cases made with
  | Err _ => simp at ran
  | Ok made =>
  simp only [ok.injEq, Option.some.injEq] at ran
  subst ran
  refine ⟨tcpFresh, tcpHost, udp, tcpNew, ?_, udpNew, setNew⟩
  cases cookie : keys.cookie with
  | none => simp only [cookie, ok.injEq] at installed; exact installed.symm
  | some k => simp only [cookie] at installed; exact installed

variable {TM UM TE B G C O UE U P Rows Addr : Type} {tm : sockets.TcpMemory TM TE B G C O}
  {um : sockets.UdpMemory UM UE U P Rows Addr} {cfg : sockets.layout.SocketConfig}
  {memory : fictionet_net.iface.build.SetMemory TM UM TE B G C O UE U P Rows Addr}
  {keys : fictionet_net.iface.build.SetKeys} {tcp host : fictionet_layer_tcp.Tcp TM B G C O}

/-- No set when TCP refuses its memory. -/
theorem set_of_tcp_refused
    (tcpNew : fictionet_layer_tcp.Tcp.new tm.fictionet_layer_tcpmemoryMemoryInst cfg.tcp
      { rows := memory.tcp_rows, owed := memory.tcp_owed } keys.isn.seed = ok none) :
    fictionet_net.iface.build.set_of tm um cfg memory keys = ok none :=
  thenOk (a := keys.isn.seed) rfl (thenOk tcpNew rfl)

/-- What `set_of` does once TCP has its memory and the user's cookie key. -/
private theorem set_of_tcp_made {out}
    (tcpNew : fictionet_layer_tcp.Tcp.new tm.fictionet_layer_tcpmemoryMemoryInst cfg.tcp
      { rows := memory.tcp_rows, owed := memory.tcp_owed } keys.isn.seed = ok (some tcp))
    (installed : TcpLayerTopStart.InstallsCookieKey tm.fictionet_layer_tcpmemoryMemoryInst tcp host
      (keys.cookie.map (·.seed)))
    {udp} (udpNew : fictionet_layer_udp.Udp.new um.fictionet_layer_udpmemoryMemoryInst cfg.udp
      (udpHostOf keys.udp_ports.seed) { rows := memory.udp_rows, addresses := memory.udp_addresses } = ok udp)
    (rest : (match (generalizing := false) udp with
      | none => ok none
      | some udp => do
        let made ← sockets.SocketSet.new tm um cfg.id (host, memory.tcp_entries) (udp, memory.udp_entries)
          (capacitiesOf cfg)
        match made with
        | core.result.Result.Ok set => ok (some set)
        | core.result.Result.Err _ => ok none) = ok out) :
    fictionet_net.iface.build.set_of tm um cfg memory keys = ok out := by
  refine thenOk (a := keys.isn.seed) rfl (thenOk tcpNew (thenOk (a := host) ?_
    (thenOk (a := keys.udp_ports.seed) rfl (thenOk udpNew rest))))
  revert installed
  cases keys.cookie with
  | none => exact fun same => congrArg ok (Eq.symm same)
  | some k => exact id

/-- No set when UDP refuses its memory. -/
theorem set_of_udp_refused
    (tcpNew : fictionet_layer_tcp.Tcp.new tm.fictionet_layer_tcpmemoryMemoryInst cfg.tcp
      { rows := memory.tcp_rows, owed := memory.tcp_owed } keys.isn.seed = ok (some tcp))
    (installed : TcpLayerTopStart.InstallsCookieKey tm.fictionet_layer_tcpmemoryMemoryInst tcp host
      (keys.cookie.map (·.seed)))
    (udpNew : fictionet_layer_udp.Udp.new um.fictionet_layer_udpmemoryMemoryInst cfg.udp
      (udpHostOf keys.udp_ports.seed) { rows := memory.udp_rows, addresses := memory.udp_addresses } = ok none) :
    fictionet_net.iface.build.set_of tm um cfg memory keys = ok none :=
  set_of_tcp_made tcpNew installed udpNew rfl

/-- With both layers made, the set is what `SocketSet::new` answers. -/
theorem set_of_layers_made {udp made}
    (tcpNew : fictionet_layer_tcp.Tcp.new tm.fictionet_layer_tcpmemoryMemoryInst cfg.tcp
      { rows := memory.tcp_rows, owed := memory.tcp_owed } keys.isn.seed = ok (some tcp))
    (installed : TcpLayerTopStart.InstallsCookieKey tm.fictionet_layer_tcpmemoryMemoryInst tcp host
      (keys.cookie.map (·.seed)))
    (udpNew : fictionet_layer_udp.Udp.new um.fictionet_layer_udpmemoryMemoryInst cfg.udp
      (udpHostOf keys.udp_ports.seed) { rows := memory.udp_rows, addresses := memory.udp_addresses } = ok (some udp))
    (setNew : sockets.SocketSet.new tm um cfg.id (host, memory.tcp_entries) (udp, memory.udp_entries)
      (capacitiesOf cfg) = ok made) :
    fictionet_net.iface.build.set_of tm um cfg memory keys =
      ok (match (generalizing := false) made with | .Ok set => some set | .Err _ => none) :=
  set_of_tcp_made tcpNew installed udpNew (thenOk setNew (by cases made <;> rfl))

end NetCalls
