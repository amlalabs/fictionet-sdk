import StackProofs.Top.Accept.HopLacks
import StackProofs.Top.Accept.PutOffAtRest
import StackProofs.Top.Accept.RecordGoes
import StackProofs.Top.Accept.TcpAtRest
import StackProofs.Top.Glue.QuietTcpPutOff
import TcpLayer.Top.Wake.TextTimed

/-! # The hop of a connection that a poll leaves put off had no link address

A connection that is put off after a poll was put off where the poll had nothing more to send
(`LoopAfter.put_off_before`), between the same ends. There its path waited: the hop had no link address (`PathsWait`), and
IP gives the path the same hop after the poll (`HopsKept`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip (natBytes)
open IpLayerTop LinkLayerState
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {begun mid after : p.State} {m mb mm next : PublicModel p}
  {seen received quiet rest : List (PublicObservation p)} {g : Program} {r : Records}

/-- **The hop of a connection that is put off after a poll had no link address** where the poll had nothing more to send. -/
theorem _root_.StackGlue.Poll.QuietAt.put_off_lacks (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (hops : HopsKept mid.ifaceState.stack.ip after.ifaceState.stack.ip) (stood : Stood codeOffsets s n after next g r)
    {nm : TcpName} {c : Inc fictionet_interface_datagrams.IcmpMessage}
    (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu after.sockets.tcp.host next.base.mtu)
      (tcpNameId nm))
    (held : ¬ NotHeld s r (connectionPath r nm c).source) {a : _root_.Link.Nd.Ip6}
    (goes : GoesTo s r after.ifaceState.stack.last_now.val (connectionPath r nm c) a.toList)
    (unique : ∀ hop, GoesTo s r after.ifaceState.stack.last_now.val (connectionPath r nm c) hop → hop = a.toList) :
    HopLacks mid.ifaceState.stack a := by
  have ⟨reached, records, holds⟩ := And.intro stood.with_.reached (And.intro stood.with_.records stood.with_.holds)
  have ⟨_, _, _, named, reads, now_, _, same⟩ := current
  obtain ⟨-, reads, now_⟩ := reads_at_model holds records named reads now_
  have rel := reached.tcp.1
  have before := at_.reached.tcp.1
  rw [← at_.rest.base] at before
  have time : after.ifaceState.stack.last_now = mid.ifaceState.stack.last_now := at_.clock.2.trans at_.clock.1.symm
  have clock : mid.sockets.tcp.host.clock.val ≤ mid.ifaceState.stack.last_now.val :=
    (TcpTop.clock_grows before (at_.rest.tcpLog ▸ rel)).trans (time ▸ stood.tcp_clock)
  obtain ⟨_, _, _, _, _, here, run, sweep, -, set⟩ := at_.after_ran
  obtain ⟨was, ends⟩ := run.put_off_before here at_.reached at_.tcp clock sweep (set ▸ put)
  obtain ⟨network, tos, local_, remote, octet, since, waits⟩ := TcpTop.PutOffOnly.connection_after
    (s₀ := tcpAtMtu mid.sockets.tcp.host next.base.mtu) (s₁ := tcpAtMtu after.sockets.tcp.host next.base.mtu)
    (TcpTop.PutOffOnly.at_mtu.mpr (at_.paths.waits _ clock)) before was (set ▸ ends)
    (TcpTop.PutOffOnly.at_mtu.mpr (stood.paths.waits _ stood.tcp_clock)) rel put reads now_
  rw [same] at local_ remote
  obtain ⟨service, away⟩ := stood.put_off_ends current put remote octet
  have early : mid.ifaceState.stack.last_now.val < U64.max := time ▸ by have := stood.clock_early; omega
  have now_ : after.ifaceState.stack.last_now = mid.sockets.tcp.host.clock :=
    time.trans (UScalar.eq_of_val_eq (Nat.le_antisymm (callTime_eq_val_of_lt_max early ▸ since) clock))
  have waits : SegmentWaits mid.ifaceState.stack after.ifaceState.stack.last_now none network tos :=
    now_ ▸ (waits (now_.symm.trans time)).1
  unfold connectionPath at held goes unique
  rw [local_, remote, ← service] at held goes unique
  obtain ⟨view, read⟩ := IpReads.exists StackDriven.ipMem_laws mid.ifaceState.stack.ip
  obtain ⟨_, read', routed⟩ := hops view read
  cases network with
  | V4 source destination =>
    have holds4 := holds4_of_records reached records holds read' held
    obtain ⟨_, run, recorded⟩ := reached.record_hop4 read'
    have first := goes.in_run stood (holds.ip ▸ records.ipLog ▸ run.any_start)
    rw [holds.ip] at first
    obtain ⟨_, -, is⟩ := ((recorded source).2 holds4 _ destination tos _).mp first
    have := congrArg List.length is
    simp [natBytes] at this
  | V6 source destination =>
    have holds6 := holds6_of_records reached records holds read' held
    rw [show IpHostView.toIpAdmissionView _ = _ from routed] at holds6
    cases next_ : view.nextHop6 after.ifaceState.stack.last_now destination with
    | none =>
      obtain ⟨_, run, -, recorded⟩ := reached.record_hop6 read'
      have first := goes.in_run stood (holds.ip ▸ records.ipLog ▸ run.any_start)
      have none_ := (recorded source).2 after.ifaceState.stack.last_now destination tos.val
      rw [routed.next_hop6, next_, ← holds.ip] at none_
      exact (none_ ⟨_, first⟩).elim
    | some hop =>
      have goes := goes6_of_records reached records holds read' source tos.val ((routed.next_hop6 _ _).trans next_)
      exact ⟨view, source, hop, read, holds6, (sixteen_octets hop).symm.trans (unique _ goes),
        (waits (fun _ => away) view hop read holds6 next_).1⟩

end StackAccept
