import StackProofs.Top.Glue.QuietReplySuffix
import StackProofs.Top.Accept.PathLacks
import StackProofs.Top.Accept.ResetSource
import StackProofs.Top.Accept.ResetAtRest

/-! # A reply that stayed first had no link address where the poll became quiet -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {begun mid after : p.State}
  {m mb mm next : PublicModel p} {seen received quiet rest : List (PublicObservation p)} {g : Program} {r : Records}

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
    have path := reset_path (TcpTop.TcpRel.first_reply_path stood.with_.reached.tcp.1 stayed
      ((at_.paths.waits _ clock).plain.owed _ first.owes).1 (stood.with_.records.tcpLog ▸ owed) firstOnRecord)
    have source := held.resolve_right fun zero => reset_source stood owed firstOnRecord zero.1
    have unique hop there := sole hop (.reset st q tail owed firstOnRecord held there)
    rw [path] at goes unique
    rw [show (endsOf q).1 = _ from congrArg FictionetSpec.Ip.Host.PathKey.source path] at source
    exact path_lacks (who := some head) at_.after_quiet.hops stood (time ▸ waits) nofun source goes unique

end StackAccept
