import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.UdpRow
import StackProofs.Effect.AddTcp
import StackProofs.Effect.AddUdp
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TcpRowsFilled
import StackProofs.Top.Glue.PollReturnsTrace

/-! # A network a program reached, from one stack call to the next

`Live` is what the stack proves of every state of its public trace. It holds after each call, and on it the
next call returns. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n : NetOf p} {dev : p.D} {before after : p.State}

def Live (state : p.State) : Prop := ∃ m : PublicModel p, PublicReached p state m ∧ PublicTablesKept p state

theorem Reached.live (reached : Reached n) : ∃ dev : p.D, Live (stateOf n dev) := by
  obtain ⟨dev, _, ⟨start⟩, ⟨calls⟩⟩ := reached
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  exact ⟨dev, calls.tablesKept first (start.tablesKept first)⟩

theorem Reached.tcp_sized (reached : Reached n) : StackEffect.TcpTableSized p.tcp n.sockets.tcp :=
  have ⟨_, _, _, kept⟩ := reached.live
  kept.tcp.seated.sized

theorem Reached.tcp_filled (reached : Reached n) : StackAccept.TcpRowsFilled p n.sockets.tcp :=
  have ⟨_, _, ⟨start⟩, ⟨calls⟩⟩ := reached
  StackAccept.public_net_tcp_rows_filled start calls

theorem Live.step (live : Live before) (call : PublicCall p before after) : Live after := by
  obtain ⟨_, reached, kept⟩ := live
  obtain ⟨_, _, _, next⟩ := public_call_steps call reached
  exact ⟨_, next, reached.tablesKept kept call⟩

theorem Live.returns (live : Live before) (ask : PublicAsk p) (still : ask.movesFrames = false)
    (needs : ask.Needs before) : ask.Returns before := by
  obtain ⟨_, reached, kept⟩ := live
  exact reached.other_calls_return kept ask still needs

/-- An open that returned and left a live network, then gives the row back when it was refused, returns. -/
private theorem tcp_given_back {S E : Type} {opened : Result (SocketAnswer S E × NetOf p)} {h : sockets.TcpHandle}
    (minted : h.tag ≠ 0#u64) (returned : ∃ answer left, opened = ok (answer, left) ∧ Live (stateOf left dev)) :
    ∃ answer, (do
      let (answer, left) ← opened
      match answer with
      | .Ok socket => ok (.Ok socket, left)
      | .Err e => do
        let (_, ss) ← sockets.SocketSet.remove_tcp p.tcp p.udp left.sockets h
        ok (.Err e, withSockets left ss) : Result (SocketAnswer S E × NetOf p)) = ok answer := by
  obtain ⟨answer, left, rfl, live⟩ := returned
  cases answer with
  | Ok socket => exact ⟨(.Ok socket, left), by rw [Std.bind_ok]; rfl⟩
  | Err e =>
    obtain ⟨gone, last, remove⟩ := live.returns (.removeTcp h minted) rfl trivial
    have remove : sockets.SocketSet.remove_tcp p.tcp p.udp left.sockets h = ok (gone, last) := remove
    refine ⟨(.Err e, withSockets left last), ?_⟩
    rw [Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [remove, Std.bind_ok]
    rfl

/-- What opens the new TCP socket returns on every live network, and leaves one: then the whole does. -/
theorem on_new_tcp_returns {S E : Type} {full noOption noPort : E} {named : LocalEnd} {buffers : TcpBuffers} {options : TcpOptions}
    {opening : NetOf p → ListenEnd → sockets.TcpHandle → Result (SocketAnswer S E × NetOf p)} (live : Live (stateOf n dev))
    (opens : ∀ (made : NetOf p) (own : ListenEnd) (h : sockets.TcpHandle), forStack named = some own → h.tag ≠ 0#u64 →
      made.iface = n.iface → Live (stateOf made dev) →
        ∃ answer left, opening made own h = ok (answer, left) ∧ Live (stateOf left dev)) :
    ∃ answer, onNewTcp full noOption noPort n named buffers options opening = ok answer := by
  obtain ⟨added, next, add⟩ := live.returns (.addTcp buffers) rfl trivial
  have made : Live (stateOf (withSockets n next) dev) := live.step (.addTcp buffers added next add)
  have add : sockets.SocketSet.add_tcp p.tcp p.udp n.sockets buffers = ok (added, next) := add
  unfold onNewTcp
  split
  · exact ⟨_, rfl⟩
  cases asks : forStack named with
  | none => exact ⟨_, rfl⟩
  | some own =>
  dsimp only
  rw [add, Std.bind_ok, Std.uncurry_apply_pair]
  cases added with
  | Err e => exact ⟨_, rfl⟩
  | Ok h =>
    have ⟨minted, _⟩ := StackEffect.add_tcp_named p.storage.tcpEntries add
    obtain ⟨set, tcp, change⟩ := made.returns (.setTcpOptions h minted options) rfl trivial
    have changed : Live (stateOf (withTcp (withSockets n next) tcp) dev) :=
      made.step (.setTcpOptions h minted options set tcp change)
    have change : sockets.tcp.TcpSockets.set_options p.tcp next.tcp h options = ok (set, tcp) :=
      StackEffect.tcp_view_set_options p.tcp ▸ change
    dsimp only
    rw [change, Std.bind_ok, Std.uncurry_apply_pair]
    exact tcp_given_back (dev := dev) minted (opens _ own h asks minted rfl changed)

/-- The same for UDP: an open that returned and left a live network, then gives the row back when it was refused, returns. -/
private theorem udp_given_back {S E : Type} {opened : Result (SocketAnswer S E × NetOf p)} {h : sockets.UdpHandle}
    (minted : h.tag ≠ 0#u64) (returned : ∃ answer left, opened = ok (answer, left) ∧ Live (stateOf left dev)) :
    ∃ answer, (do
      let (answer, left) ← opened
      match answer with
      | .Ok socket => ok (.Ok socket, left)
      | .Err e => do
        let (_, ss) ← sockets.SocketSet.remove_udp p.tcp p.udp left.sockets h
        ok (.Err e, withSockets left ss) : Result (SocketAnswer S E × NetOf p)) = ok answer := by
  obtain ⟨answer, left, rfl, live⟩ := returned
  cases answer with
  | Ok socket => exact ⟨(.Ok socket, left), by rw [Std.bind_ok]; rfl⟩
  | Err e =>
    obtain ⟨gone, last, remove⟩ := live.returns (.removeUdp h minted) rfl trivial
    have remove : sockets.SocketSet.remove_udp p.tcp p.udp left.sockets h = ok (gone, last) := remove
    refine ⟨(.Err e, withSockets left last), ?_⟩
    rw [Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    rw [remove, Std.bind_ok]
    rfl

/-- The same for UDP. -/
theorem on_new_udp_returns {S E : Type} {full noOption noPort : E} {named : LocalEnd} {buffers : UdpBuffers} {options : UdpOptions}
    {opening : NetOf p → ListenEnd → sockets.UdpHandle → Result (SocketAnswer S E × NetOf p)}
    (fromNew : MadeByNew options.ip_options) (live : Live (stateOf n dev))
    (opens : ∀ (made : NetOf p) (own : ListenEnd) (h : sockets.UdpHandle), h.tag ≠ 0#u64 →
      Live (stateOf made dev) → ∃ answer left, opening made own h = ok (answer, left) ∧ Live (stateOf left dev)) :
    ∃ answer, onNewUdp full noOption noPort n named buffers options opening = ok answer := by
  obtain ⟨added, next, add⟩ := live.returns (.addUdp buffers) rfl trivial
  have made : Live (stateOf (withSockets n next) dev) := live.step (.addUdp buffers added next add)
  have add : sockets.SocketSet.add_udp p.tcp p.udp n.sockets buffers = ok (added, next) := add
  unfold onNewUdp
  split
  · exact ⟨_, rfl⟩
  cases forStack named with
  | none => exact ⟨_, rfl⟩
  | some own =>
  dsimp only
  rw [add, Std.bind_ok, Std.uncurry_apply_pair]
  cases added with
  | Err e => exact ⟨_, rfl⟩
  | Ok h =>
    obtain ⟨_, _, row⟩ := StackEffect.add_udp_new p.storage.udpEntries add
    have minted := row.tag
    obtain ⟨set, udp, change⟩ := made.returns (.setUdpOptions h minted options fromNew) rfl trivial
    have changed : Live (stateOf (withUdp (withSockets n next) udp) dev) :=
      made.step (.setUdpOptions h minted options fromNew set udp change)
    have change : sockets.udp_calls.UdpSockets.set_options p.udp next.udp h options = ok (set, udp) :=
      StackEffect.udp_view_set_options p.udp ▸ change
    dsimp only
    rw [change, Std.bind_ok, Std.uncurry_apply_pair]
    exact udp_given_back (dev := dev) minted (opens _ own h minted changed)

end NetAccept
