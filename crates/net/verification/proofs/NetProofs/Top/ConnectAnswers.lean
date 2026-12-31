import NetProofs.Lemmas.Calls.ForStack
import NetProofs.Lemmas.Calls.NoTcp
import NetProofs.Lemmas.Calls.Peers
import NetProofs.Lemmas.Calls.Routed
import NetProofs.Lemmas.Calls.TcpSuits
import NetProofs.Top.Calls.OpenNames
import StackProofs.Effect.GivenReads
import StackProofs.Effect.SetTcpOptions
import StackProofs.Effect.Sockets.ActiveEnds
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TcpConnectEnds
import StackProofs.Top.Accept.TcpOptionsBack
import StackProofs.Top.Accept.WayByLists
import StackProofs.Top.Glue.PollPublicTcpConnectStatus

/-! # What `connect` answers on a network a program reached

The clause `connects` of `OpensMeet`, with the clause's own text, for the call that runs: the socket a taken
`connect` gives is new and in SYN-SENT to the remote the program named, from an end the network has a way from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p}

/-- Where the stack reaches a next hop and no routes wait for a poll, the network has a way: `state` has the addresses
and routes that `n` shows. -/
private theorem way_of_reaches {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (clear : state.ifaceState.changed = false) (given : state.ifaceState.cx = n.iface.core.cx) {source remote : addresses.Address}
    (good : sockets.tcp_calls.bad_remote remote = ok false)
    (way : Stack.reaches p.link.mem p.ip.mem state.ifaceState.stack source remote = ok true) : ¬ NoWay n source remote := by
  cases source with
  | V6 _ => exact id
  | V4 source =>
  cases remote with
  | V6 _ => exact id
  | V4 remote =>
  rintro ⟨held, listed, readHeld, readListed, offAddrs, offRoutes, near, far⟩
  obtain ⟨_, again, isHeld⟩ := StackEffect.interface_ip_addrs_reads n.iface.core
  cases Library.ok_inj (again.symm.trans readHeld)
  obtain ⟨_, again, isListed⟩ := StackEffect.interface_routes_reads n.iface.core
  cases Library.ok_inj (again.symm.trans readListed)
  have covers {cidr : addresses.Cidr} (inside : InPrefix cidr (core.num.U32.from_be_bytes remote).val) :
      Covers cidr remote := by
    obtain ⟨four, shares⟩ := inside
    cases at_ : cidr.address with
    | V6 _ => rw [at_] at four; cases four
    | V4 net => rw [at_] at shares; exact ⟨net, at_, shares.symm⟩
  rcases way_by_lists reached clear way with (link | link) | nowhere | ⟨c, inside, net⟩ | ⟨r, inside, net⟩
  · exact near link
  · exact far link
  · simp only [sockets.tcp_calls.bad_remote, lift, Std.bind_ok, Result.ok.injEq, Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at good
    scalar_tac
  · exact offAddrs c (by rw [isHeld, ← given]; exact inside) (covers net)
  · exact offRoutes r (by rw [isListed, ← given]; exact inside) (covers net)

/-- "Active open": the handle is new, and it names a socket in SYN-SENT between the ends the program named, with the memory and
the options asked for. -/
theorem connect_connects {T S : Type} {toRemote : core.convert.Into T RemoteEnd}
    {toLocal : core.convert.Into S LocalEnd} {to_ : T} {from_ : S} {buffers : TcpBuffers} {options : TcpOptions}
    {remote : RemoteEnd} {named : LocalEnd} {stream : TcpStream} (reached : Reached n)
    (converted : toRemote.into to_ = ok remote) (convertedLocal : toLocal.into from_ = ok named)
    (ran : nativeOpens.connect p toRemote toLocal n to_ from_ buffers options = ok (.Ok stream, left)) :
    remote.port ≠ 0#u16 ∧ ¬ NoHops options ∧ ¬ TcpMisfit buffers ∧ ¬ NoPeer remote.address ∧ NoTcp n stream.h ∧
      TcpPicked n buffers [stream.h.row.val] ∧ TcpHas left stream.h.row.val buffers ∧ TcpReads left stream.h options ∧
      TcpIs left stream.h fun s => s.state = .SynSent ∧ s.remote = some remote ∧
        ∃ here, s.local = some here ∧ (routed n = ok n → ¬ NoWay n here.address remote.address) ∧ here.port ≠ 0#u16 ∧
          (∀ port, named.port = .Number port → here.port = port) ∧ ∀ a, named.address = some a → here.address = a := by
  obtain ⟨dev, m, first, kept⟩ := reached.live
  have filled := reached.tcp_filled
  have opened := connect_names reached dev ran
  have fresh : NoTcp n stream.h := no_tcp kept.tcp.ready.entries opened.names.tag opened.free
  obtain ⟨_, _, is, isLocal, made⟩ := connect (dev := dev) ran
  cases Library.ok_inj (is.symm.trans converted)
  cases Library.ok_inj (isLocal.symm.trans convertedLocal)
  split at made
  · cases made.1
  next fits =>
  obtain ⟨calls, made⟩ := made
  have found := opened.names.found
  generalize after : stateOf left dev = last at calls made
  generalize took : (core.result.Result.Ok stream : core.result.Result _ _) = answer at made
  have sockets_eq : left.sockets = last.sockets := by rw [← after]; rfl
  unfold TcpIs TcpReads
  rw [sockets_eq] at found ⊢
  cases made with
  | taken h minted next added set changed own asks last nextIface connect =>
    cases took
    obtain ⟨_, _, _, r1⟩ := public_call_steps (.addTcp buffers _ next added) first
    obtain ⟨_, _, _, r2⟩ := public_call_steps (.setTcpOptions h minted options _ set changed) r1
    obtain ⟨_, _, _, r3⟩ := public_call_steps (.connect h minted remote own _ last nextIface connect) r2
    have k1 := first.tcpTableKept kept.tcp (.addTcp buffers _ next added)
    have k2 := r1.tcpTableKept k1 (.setTcpOptions h minted options _ set changed)
    have k3 := r2.tcpTableKept k2 (.connect h minted remote own _ last nextIface connect)
    obtain ⟨picked, has⟩ := add_tcp_picks first kept.tcp filled added
    -- Neither call after `add_tcp` changes the memory of the row, and the second not its settings.
    obtain ⟨_, _, _, read, now⟩ := StackEffect.add_tcp_named p.storage.tcpEntries added
    obtain ⟨_, slot⟩ := k1.seated.row _ read _ _ now
    have second := r1.tcp_memory_kept k1 (.setTcpOptions h minted options _ set changed) rfl rfl slot
      fun _ _ => by rintro (is | is) <;> cases is
    have changed := StackEffect.tcp_view_set_options _ ▸ changed
    obtain ⟨_, settings, of⟩ := tcp_options_settings minted changed
    obtain ⟨_, _, readSet, here, -⟩ := id settings
    obtain ⟨_, slot⟩ := k2.seated.row _ readSet _ _ here
    have third := r2.tcp_memory_kept k2 (.connect h minted remote own _ last nextIface connect) rfl rfl slot
      fun _ _ => by rintro (is | is) <;> cases is
    have connect := StackEffect.tcp_view_connect _ ▸ connect
    have reads := tcp_options_back k3.fit found ((tcpSettingsAt_frame p.storage.tcpEntries).connect
      (fun _ _ _ => tcpSettingsAt_opens p.storage.tcpEntries) connect settings) of
    obtain ⟨source, drawn, port, ends, nonzero, fixed, status, told, state, here, there⟩ :=
      tcp_connect_status r3.tcpLive connect found
    obtain ⟨remotePort, good, way⟩ := StackEffect.active_ends_passed ends
    obtain ⟨chosen, -, isDrawn⟩ := active_ends_chosen ends
    obtain ⟨address, any, number⟩ := forStack_port asks
    refine ⟨remotePort, StackEffect.tcp_set_options_hops changed, fits, peer_of_good good, fresh, picked,
      has.kept ?_, reads, status, told, state, there, _, here,
      fun still => way_of_reaches r2 (routed_applied (dev := dev) still).clear rfl good way, nonzero, fun asked same => ?_, fun a same => ?_⟩
    · rw [handleRow_val] at second third
      rw [tcpMemoryOf, sockets_eq]
      exact third.trans second
    · refine (fixed ?_).trans (number asked same)
      rw [isDrawn, decide_eq_false_iff_not, any, same]
      nofun
    · rw [address, same] at chosen
      exact chosen
  | _ => cases took

end NetAccept
