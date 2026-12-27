import StackProofs.Top.Glue.QuietReplySuffix
import StackProofs.Top.Accept.HopLacks
import StackProofs.Top.Accept.ResetSource
import StackProofs.Top.Accept.RecordGoes
import StackProofs.Top.Accept.ResetAtRest

/-! # A reply that stayed first had no link address where the poll became quiet -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip (natBytes)
open IpLayerTop LinkLayerState
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTop (localAddrOf remoteAddrOf)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {begun mid after : p.State}
  {m mb mm next : PublicModel p} {seen received quiet rest : List (PublicObservation p)} {g : Program} {r : Records}

/-- A reset whose path waited has no link address at the quiet point if its final path has just one allowed hop. -/
theorem reset_hop_lacks (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (hops : HopsKept mid.ifaceState.stack.ip after.ifaceState.stack.ip) (stood : Stood codeOffsets s n after next g r)
    {q : QueuedReply} {who : Option fictionet_layer_tcp.Owed}
    {network : fictionet_proto_tcp.segment.Network} {tos : U8} (path : TcpTop.GoesOver network tos q)
    (waits : SegmentWaits mid.ifaceState.stack mid.ifaceState.stack.last_now who network tos)
    (away : ∀ {src dst}, network = .V6 src dst → who = none → Away6 dst)
    {a : _root_.Link.Nd.Ip6} {addressing : iface.Addressing}
    (still : Wants codeOffsets s r g addressing after.ifaceState.stack.last_now.val a.toList (.reset q))
    (sole : ∀ hop, Wants codeOffsets s r g addressing after.ifaceState.stack.last_now.val hop (.reset q) → hop = a.toList) :
    HopLacks mid.ifaceState.stack a := by
  have time := at_.clock.2.trans at_.clock.1.symm
  cases still with
  | reset endState _ endTail finalOwed finalFirst from_ goes =>
    have held := from_.resolve_right fun zero => reset_source stood finalOwed finalFirst zero.1
    have unique : ∀ hop, GoesTo s r after.ifaceState.stack.last_now.val
        (pathOf (endsOf q).1 (endsOf q).2 (serviceOf q)) hop → hop = a.toList :=
      fun hop there => sole hop (.reset endState q endTail finalOwed finalFirst from_ there)
    have path := reset_path path
    rw [path] at goes unique
    have ends : (endsOf q).1 = wireOf (localAddrOf network) := congrArg FictionetSpec.Ip.Host.PathKey.source path
    rw [ends] at held
    have waits : SegmentWaits mid.ifaceState.stack after.ifaceState.stack.last_now who network tos := time.symm ▸ waits
    obtain ⟨view, read⟩ := IpReads.exists StackDriven.ipMem_laws mid.ifaceState.stack.ip
    obtain ⟨_, read', routed⟩ := hops view read
    have ⟨reached, records, holds⟩ := And.intro stood.with_.reached (And.intro stood.with_.records stood.with_.holds)
    cases network with
    | V4 source destination =>
      have holds4 := holds4_of_records reached records holds read' held
      obtain ⟨_, run, recorded⟩ := reached.record_hop4 read'
      have actual := goes.in_run stood (holds.ip ▸ records.ipLog ▸ run.any_start)
      rw [holds.ip] at actual
      obtain ⟨_, -, octets⟩ := ((recorded source).2 holds4 _ destination tos _).mp actual
      have := congrArg List.length octets
      simp [natBytes] at this
    | V6 source destination =>
      have holds6 := holds6_of_records reached records holds read' held
      rw [show IpHostView.toIpAdmissionView _ = _ from routed] at holds6
      cases next_ : view.nextHop6 after.ifaceState.stack.last_now destination with
      | none =>
        obtain ⟨_, run, -, recorded⟩ := reached.record_hop6 read'
        have actual := goes.in_run stood (holds.ip ▸ records.ipLog ▸ run.any_start)
        have none_ := (recorded source).2 after.ifaceState.stack.last_now destination tos.val
        rw [routed.next_hop6, next_, ← holds.ip] at none_
        exact (none_ ⟨_, actual⟩).elim
      | some hop =>
        have goes := goes6_of_records reached records holds read' source tos.val
          ((routed.next_hop6 _ _).trans next_)
        exact ⟨view, source, hop, read, holds6, (sixteen_octets hop).symm.trans (unique _ goes),
          (waits (away rfl) view hop read holds6 next_).1⟩

/-- The record's first reply lacks a link address at the quiet point if the native head there is waiting below TCP. -/
theorem _root_.StackGlue.Poll.QuietAt.reset_lacks_of_waiting_head
    (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (stood : Stood codeOffsets s n after next g r) (ethernet : mid.ifaceState.stack.link.medium = .Ethernet)
    {head : fictionet_layer_tcp.Owed}
    (first : TcpLayerNoHangs.FirstOwed p.tcp.fictionet_layer_tcpmemoryMemoryInst mid.sockets.tcp.host head)
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {len : Usize}
    (before : LowerAt mm (unlimitedStack mid.ifaceState.stack))
    (wire : head.wire_len = ok len) (asks : fictionet_layer_tcp.send_of_owed head len = ok rq)
    (short : rq.payload.val ≤ 32)
    (source : match rq.destination with
      | .V4 _ => ∃ src, rq.source = .V4 src ∧ core.num.U32.from_be_bytes src ≠ 0#u32
      | .V6 _ => ∃ src, rq.source = .V6 src ∧ core.num.U128.from_be_bytes src ≠ 0#u128)
    (waiting : ReplyWaitsBelow mid.ifaceState.stack rq)
    (waits : SegmentWaits mid.ifaceState.stack mid.ifaceState.stack.last_now (some head) head.ends.network head.tos)
    {q : QueuedReply} {a : _root_.Link.Nd.Ip6} {addressing : iface.Addressing}
    (still : Wants codeOffsets s r g addressing after.ifaceState.stack.last_now.val a.toList (.reset q))
    (sole : ∀ hop, Wants codeOffsets s r g addressing after.ifaceState.stack.last_now.val hop (.reset q) → hop = a.toList) :
    HopLacks mid.ifaceState.stack a := by
  have rel := at_.reached.tcp.1
  rw [← at_.rest.base] at rel
  have time := at_.clock.2.trans at_.clock.1.symm
  have clock : mid.sockets.tcp.host.clock.val ≤ mid.ifaceState.stack.last_now.val :=
    (TcpTop.clock_grows rel (at_.rest.tcpLog ▸ stood.with_.reached.tcp.1)).trans (time ▸ stood.tcp_clock)
  have early : mid.ifaceState.stack.last_now.val < U64.max - 1 := by
    have := PublicPollAt.clock_early at_.reached
    omega
  obtain ⟨isIp, _, _, _, _, here, run, sweep, _, set⟩ := at_.after_ran
  have kind : isIp = false := by
    obtain ⟨_, start, _, kind⟩ := here
    rw [← start.lower.medium, ethernet] at kind
    exact kind
  have kept := run.keeps_waiting_reply before at_.lower.2 wire asks short source waiting early ethernet
    rfl here kind at_.settles first clock sweep
  cases still with
  | reset st _ tail owed firstOnRecord held goes =>
    have stayed : TcpLayerNoHangs.FirstOwed p.tcp.fictionet_layer_tcpmemoryMemoryInst
        (tcpAtMtu after.sockets.tcp.host next.base.mtu) head := set.symm ▸ kept
    have path := TcpTop.TcpRel.first_reply_path stood.with_.reached.tcp.1 stayed ((at_.paths.waits _ clock).plain.owed _ first.owes).1 (stood.with_.records.tcpLog ▸ owed) firstOnRecord
    exact reset_hop_lacks at_ at_.after_quiet.hops stood path waits (fun _ => nofun) (.reset st q tail owed firstOnRecord held goes) sole

end StackAccept
