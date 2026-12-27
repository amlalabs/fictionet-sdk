import StackProofs.Top.Accept.PathLacks
import StackProofs.Top.Accept.PutOffAtRest
import StackProofs.Top.Accept.ResetAtRest
import StackProofs.Top.Accept.ResetSource
import StackProofs.Top.Accept.TcpAtRest
import StackProofs.Top.Glue.QuietTcpEmptyOwed
import TcpLayer.Top.Wake.TextTimed

/-! # A reset left behind after an empty quiet point had no link address to go to

When TCP's native reply ring was empty where the poll had nothing more to send, any reset owed at the end of the poll
came from a connection that was already put off there (`OwedFromPutOff`, `LoopAfter.keeps_owed_origin`). Its path waited
there (`SegmentWaits`), and IP gives it the same hop after the poll (`HopsKept`), so that hop had no link address where
the poll stopped sending (`path_lacks`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTop (localAddrOf remoteAddrOf)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {begun mid after : p.State} {m mb mm next : PublicModel p}
  {seen received quiet rest : List (PublicObservation p)} {g₁ : Program} {before more : Records} {clock : Int}

private theorem farEnd_of_follows {remote : AddressesRoutes.Address}
    (far : FarEnd mm remote) (follows : mm.Follows rest next) : FarEnd next remote := by
  rcases far with ⟨id, x, inside, port, w, t, here, b, route, same, opens, is⟩ |
    ⟨number, datagram, came_, source, specified⟩
  · refine .inl ⟨id, x, ?_, port, w, t, here, b, route, same, opens, is⟩
    rw [follows.tcpLog, TcpLayerTopJoin.project_append, toHostLog_append, Uniq.subLog_append]
    exact List.mem_append_left _ inside
  · exact .inr ⟨number, datagram, follows.tcpEvents.symm ▸ List.mem_append_left _ came_, source, specified⟩

/-- **A reset left behind after an empty quiet point had no link address to go to.** -/
theorem reset_empty_left_behind
    (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (hops : HopsKept mid.ifaceState.stack.ip after.ifaceState.stack.ip)
    (stood : Stood codeOffsets s n after next g₁ (before.and more))
    (time : after.ifaceState.stack.last_now.val = msOf clock) {addressing : iface.Addressing} {a : _root_.Link.Nd.Ip6}
    {q : QueuedReply} (left : LeftBehind codeOffsets s before g₁ more addressing (msOf clock) a (.reset q))
    (empty : mid.sockets.tcp.host.owed_len.val = 0) : HopLacks mid.ifaceState.stack a := by
  have rel := stood.with_.reached.tcp.1
  have beforeRel := at_.reached.tcp.1
  rw [← at_.rest.base] at beforeRel
  have sameTime : after.ifaceState.stack.last_now = mid.ifaceState.stack.last_now := at_.clock.2.trans at_.clock.1.symm
  have midClock : mid.sockets.tcp.host.clock.val ≤ mid.ifaceState.stack.last_now.val :=
    (TcpTop.clock_grows beforeRel (at_.rest.tcpLog ▸ rel)).trans (sameTime ▸ stood.tcp_clock)
  have early : mid.ifaceState.stack.last_now.val < U64.max := sameTime ▸ by have := stood.clock_early; omega
  obtain ⟨tableClock, t, beforeRest, rests⟩ := at_.tcp
  let P : fictionet_proto_tcp.segment.Network → U8 → Prop := fun net tos =>
    SegmentWaits mid.ifaceState.stack after.ifaceState.stack.last_now none net tos ∧
      match net with
      | .V4 _ destination => Away4 destination
      | .V6 _ destination => Away6 destination
  have startOwed : TcpTop.OwedFromPutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst t P mid.sockets.tcp.host := by
    refine (TcpTop.OwedFromPutOff.at_mtu (mtu := mm.base.mtu)).mp
      (TcpTop.OwedFromPutOff.of_empty_rests at_.reached.tcp.1
        ⟨rests.far, rests.owed, rests.putOff, rests.timeouts, rests.rows⟩ (midClock.trans beforeRest) empty
        ((TcpTop.PutOffOnly.at_mtu (mtu := mm.base.mtu)).mpr (at_.paths.waits _ midClock)) ?_)
    intro net tos ⟨since, waits⟩ far
    have now_ : after.ifaceState.stack.last_now = mid.sockets.tcp.host.clock :=
      sameTime.trans (UScalar.eq_of_val_eq (Nat.le_antisymm (callTime_eq_val_of_lt_max early ▸ since) midClock))
    have far' : FarEnd next (remoteAddrOf net) := farEnd_of_follows far at_.rest
    refine ⟨now_ ▸ (waits (now_.symm.trans sameTime)).1, ?_⟩
    cases net with
    | V4 _ _ => exact stood.away4 far'
    | V6 _ _ => exact stood.away6 far'
  obtain ⟨_, _, _, _, _, here, run, sweep, -, set⟩ := at_.after_ran
  have endOwed : TcpTop.OwedFromPutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst t P
      (tcpAtMtu after.sockets.tcp.host next.base.mtu) :=
    TcpTop.OwedFromPutOff.at_mtu.mpr
      (set ▸ run.keeps_owed_origin here at_.reached tableClock ((Nat.min_le_left _ _).trans beforeRest) startOwed sweep)
  cases left.still with
  | reset st _ others owed first source goes =>
    obtain ⟨network, tos, goesOver, pNet⟩ := endOwed.first_reply rel (stood.with_.records.tcpLog ▸ owed) first
    have path := reset_path goesOver
    have srcEq : (endsOf q).1 = wireOf (localAddrOf network) :=
      congrArg FictionetSpec.Ip.Host.PathKey.source path
    have held : ¬ NotHeld s (before.and more) (wireOf (localAddrOf network)) :=
      srcEq ▸ source.resolve_right fun zero => reset_source stood owed first zero.1
    have unique hop goes' := left.noOther hop (.reset st q others owed first source goes')
    rw [← time, path] at goes unique
    exact path_lacks hops stood pNet.1 (fun _ => by cases network <;> exact pNet.2) held goes unique

end StackAccept
