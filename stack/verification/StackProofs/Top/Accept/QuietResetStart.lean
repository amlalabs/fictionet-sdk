import StackProofs.Top.Accept.ResetHopLacks
import StackProofs.Top.Glue.ResetWaits
import StackProofs.Top.Glue.PollNetTraceLinkStage

/-! # Reading the first waiting reset at the quiet point -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip (natBytes)
open TcpLayerTop (localAddrOf)
open TcpLayerNoHangs (FirstOwed)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackGlue.Poll

open StackAccept StackAcceptJoin

variable {p : PublicProfile} {s : StackAccept.Settings} {n : Nat} {begun mid after : p.State} {m mb mm next : PublicModel p}
  {seen received quiet rest : List (PublicObservation p)} {g : Program} {r : Records}

/-- The first reset in a nonempty ring at the quiet point is put off and has a specified local address. -/
theorem QuietAt.first_waiting_reset (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (stood : Stood codeOffsets s n after next g r) (nonempty : 0 < mid.sockets.tcp.host.owed_len.val) :
    ∃ owed, FirstOwed p.tcp.fictionet_layer_tcpmemoryMemoryInst mid.sockets.tcp.host owed ∧
      SegmentWaits mid.ifaceState.stack mid.ifaceState.stack.last_now (some owed) owed.ends.network owed.tos ∧
      ResetWaits mid.ifaceState.stack owed ∧
      (match owed.ends.network with
        | .V4 source _ => source ≠ 0#u32
        | .V6 source _ => source ≠ 0#u128) := by
  have rel := at_.reached.tcp.1
  have past := rel
  rw [← at_.rest.base] at past
  have time := at_.clock.2.trans at_.clock.1.symm
  have clock : mid.sockets.tcp.host.clock.val ≤ mid.ifaceState.stack.last_now.val :=
    (TcpTop.clock_grows past (at_.rest.tcpLog ▸ stood.with_.reached.tcp.1)).trans (time ▸ stood.tcp_clock)
  obtain ⟨_, t, tick, rests⟩ := at_.tcp
  have mask := (rests.owed.resolve_left (fun empty => by rw [empty] at nonempty; exact (Nat.lt_irrefl 0) nonempty)).2
  obtain ⟨clockAt, deferred⟩ := rests.putOff (TcpTop.mask_of_owed mask)
  have same := UScalar.eq_of_val_eq (Nat.le_antisymm clock (tick.trans_eq clockAt.symm))
  have all := at_.paths.waits _ clock
  obtain ⟨head, first, waiting⟩ := all.reset mask ⟨TcpTop.mask_of_owed mask, congrArg (fun time : U64 => time.val) deferred, le_rfl⟩
  obtain ⟨other, st, q, tail, native, recorded, replies⟩ := TcpTop.TcpRel.first_reply_of_nonempty rel nonempty
  obtain rfl := TcpTop.reply_head_unique first native
  have path := TcpTop.TcpRel.first_reply_path rel native (all.plain.owed _ first.owes).1 recorded replies
  have ends : (endsOf q).1 = wireOf (localAddrOf head.ends.network) :=
    congrArg FictionetSpec.Ip.Host.PathKey.source (reset_path path)
  have nonzero := reset_source_on_prefix stood at_.reached at_.rest recorded replies
  rw [ends] at nonzero
  obtain ⟨waits, repeats⟩ := waiting.2 same
  refine ⟨head, first, same ▸ waits, repeats head (by simp), ?_⟩
  cases net : head.ends.network with
  | V4 src dest =>
    intro zero
    rw [net, zero] at nonzero
    exact nonzero (by simp [localAddrOf, wireOf, natBytes])
  | V6 src dest =>
    intro zero
    rw [net, zero] at nonzero
    exact nonzero (by simp [localAddrOf, wireOf, natBytes])

private theorem QuietAt.lower_at_quiet (at_ : QuietAt m next seen begun mid after mb mm received quiet rest) :
    LowerAt mm (unlimitedStack mid.ifaceState.stack) := by
  let lower := at_.reached.lower
  obtain ⟨_, staged⟩ := lower.lower.staged lower.unlimited_ready lower.maxTime
  have early := staged.targetTime
  rw [(callTime_eq_val_of_le_max_instant lower.maxTime).2.1] at early
  have reached := at_.lower.1.1
  exact ⟨mm.base.linkClock.to_rel staged.link
    (UScalar.eq_of_val_eq (Nat.le_antisymm (mm.base.linkClock.clock_le staged.link) (early.trans reached))),
    staged.ip, staged.clock⟩

/-- The reset named at the end lacked its link address at the quiet point when there was already a native reply there. -/
theorem _root_.StackAccept.reset_left_behind_nonempty
    (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (stood : Stood codeOffsets s n after next g r)
    (ethernet : mid.ifaceState.stack.link.medium = .Ethernet)
    (nonempty : 0 < mid.sockets.tcp.host.owed_len.val)
    {q : QueuedReply} {a : _root_.Link.Nd.Ip6} {addressing : iface.Addressing}
    (still : Wants codeOffsets s r g addressing after.ifaceState.stack.last_now.val a.toList (.reset q))
    (sole : ∀ hop, Wants codeOffsets s r g addressing after.ifaceState.stack.last_now.val hop (.reset q) → hop = a.toList) :
    HopLacks mid.ifaceState.stack a := by
  obtain ⟨head, first, waits, lowerWait, source⟩ := at_.first_waiting_reset stood nonempty
  have lower := at_.lower_at_quiet
  have told : mid.ifaceState.stack.link.owed_up_len.val = 0 := by
    simpa using (Bool.or_eq_false_iff.mp at_.owes).2
  obtain ⟨_, asks, waiting⟩ := lowerWait.now told lower at_.lower.2 source
  obtain ⟨_, wire, send⟩ := asks.send
  exact at_.reset_lacks_of_waiting_head stood ethernet first lower wire send asks.short (asks.source source)
    waiting waits still sole

end StackGlue.Poll
