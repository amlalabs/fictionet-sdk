import StackProofs.Top.Accept.PathLacks
import StackProofs.Top.Accept.PutOffAtRest
import StackProofs.Top.Accept.ResetAtRest
import StackProofs.Top.Accept.ResetSource
import StackProofs.Top.Accept.TcpAtRest
import StackProofs.Top.Glue.OwedSince
import TcpLayer.Top.Wake.PutOffSince

/-! # What a poll leaves put off had no link address to go to

What TCP owes at the end of a poll was put off where the poll had nothing more to send, or since on the path of a connection that
was put off there (`OwedSince.ends`). There its path waited (`SegmentWaits`), and IP gives it the same hop after the poll
(`HopsKept`), so that hop had no link address where the poll stopped sending (`path_lacks`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTop (localAddrOf remoteAddrOf)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {begun mid after : p.State} {m mb mm next : PublicModel p}
  {seen received quiet rest : List (PublicObservation p)} {g : Program} {r : Records}

/-- The segments of the connections put off at `mid`: each waits there, goes to a host outside, and does not stay inside this one.
-/
def PutOffThere (mid : p.State) (network : fictionet_proto_tcp.segment.Network) (tos : U8) : Prop :=
  SegmentWaits mid.ifaceState.stack mid.ifaceState.stack.last_now none network tos ∧ PutOffBelow mid.ifaceState.stack none network ∧
    match network with
    | .V4 _ destination => Away4 destination
    | .V6 _ destination => Away6 destination

private theorem farEnd_of_follows {remote : AddressesRoutes.Address}
    (far : FarEnd mm remote) (follows : mm.Follows rest next) : FarEnd next remote := by
  rcases far with ⟨id, x, inside, port, w, t, here, b, route, same, opens, is⟩ |
    ⟨number, datagram, came_, source, specified⟩
  · refine .inl ⟨id, x, ?_, port, w, t, here, b, route, same, opens, is⟩
    rw [follows.tcpLog, TcpLayerTopJoin.project_append, toHostLog_append, Uniq.subLog_append]
    exact List.mem_append_left _ inside
  · exact .inr ⟨number, datagram, follows.tcpEvents.symm ▸ List.mem_append_left _ came_, source, specified⟩

private theorem _root_.StackGlue.Poll.QuietAt.lower_at_quiet (at_ : QuietAt m next seen begun mid after mb mm received quiet rest) :
    LowerAt mm (unlimitedStack mid.ifaceState.stack) := by
  let lower := at_.reached.lower
  obtain ⟨_, staged⟩ := lower.lower.staged lower.unlimited_ready lower.maxTime
  have early := staged.targetTime
  rw [(callTime_eq_val_of_le_max_instant lower.maxTime).2.1] at early
  exact ⟨mm.base.linkClock.to_rel staged.link
    (UScalar.eq_of_val_eq (Nat.le_antisymm (mm.base.linkClock.clock_le staged.link) (early.trans (by simpa only [LinkReceiveLimit.limited_now] using at_.lower.1.1)))),
    staged.ip, staged.clock⟩

/-- **What TCP owes at the end of the poll.** All that it owed at `mid` was put off there, and the path of each reset waits. -/
private theorem _root_.StackGlue.Poll.QuietAt.owes_later (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (stood : Stood codeOffsets s n after next g r) :
    AllPutOff mid (PutOffThere mid) ∧
      (∀ {owed}, TcpLayerNoHangs.PutOffReset p.tcp.fictionet_layer_tcpmemoryMemoryInst mid.sockets.tcp.host owed →
        SegmentWaits mid.ifaceState.stack mid.ifaceState.stack.last_now (some owed) owed.ends.network owed.tos) ∧
      TcpTop.OwedFromPutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst mid.ifaceState.stack.last_now.val (PutOffThere mid)
        mid.sockets.tcp.host (tcpAtMtu after.sockets.tcp.host next.base.mtu) := by
  have clock : mid.sockets.tcp.host.clock.val ≤ mid.ifaceState.stack.last_now.val := by
    have before := at_.reached.tcp.1
    rw [← at_.rest.base] at before
    exact (TcpTop.clock_grows before (at_.rest.tcpLog ▸ stood.with_.reached.tcp.1)).trans
      ((at_.clockAfter.trans at_.clock.symm) ▸ stood.tcp_clock)
  have early : mid.ifaceState.stack.last_now.val < U64.max - 1 := by
    have := PublicPollAt.clock_early at_.reached
    omega
  obtain ⟨tableClock, _, past, rests⟩ := at_.tcp
  replace rests := rests.earlier clock past
  have all := at_.paths.waits _ clock
  have told : mid.ifaceState.stack.link.owed_up_len.val = 0 := by rw [(StackEffect.of_owes_nothing at_.owes).2]; rfl
  have there {who network tos} (waits : WaitsNow mid.ifaceState.stack mid.sockets.tcp.host.clock who network tos) :
      SegmentWaits mid.ifaceState.stack mid.ifaceState.stack.last_now who network tos ∧ PutOffBelow mid.ifaceState.stack who
          network := by
    have now_ : mid.sockets.tcp.host.clock = mid.ifaceState.stack.last_now :=
      UScalar.eq_of_val_eq (Nat.le_antisymm clock
          ((callTime_eq_val_of_lt_max (T := mid.ifaceState.stack.last_now) (by omega)).symm.trans_le waits.1))
    exact now_ ▸ (waits.2 now_).imp_right (·.now told at_.lower_at_quiet at_.lower.2.routesNow ⟨_, _, at_.reached.lower.called⟩)
  have resets {owed} (put : TcpLayerNoHangs.PutOffReset p.tcp.fictionet_layer_tcpmemoryMemoryInst mid.sockets.tcp.host owed) :=
    there (all.of_reset (fun on => ⟨on, congrArg UScalar.val (rests.putOff on).2, le_rfl⟩) put).2
  have start : AllPutOff mid (PutOffThere mid) := ⟨rests.owed, fun put => put.2.1, fun put => (resets put).2⟩
  refine ⟨start, fun put => (resets put).1, ?_⟩
  have startOwed : TcpTop.OwedFromPutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst mid.ifaceState.stack.last_now.val
      (PutOffThere mid)
      mid.sockets.tcp.host mid.sockets.tcp.host := by
    refine (TcpTop.OwedFromPutOff.at_mtu (mtu := mm.base.mtu)).mp ((TcpTop.OwedFromPutOff.since_mtu (mtu := mm.base.mtu)).mp
      (.of_rests at_.reached.tcp.1 ⟨rests.far, rests.owed, rests.putOff, rests.timeouts, rests.rows⟩ clock early
        (TcpTop.PutOffOnly.at_mtu.mpr all) fun net tos waits far => ?_))
    have far : FarEnd next (remoteAddrOf net) := farEnd_of_follows far at_.rest
    refine ⟨(there waits).1, (there waits).2, ?_⟩
    cases net with
    | V4 => exact stood.away4 far
    | V6 => exact stood.away6 far
  obtain ⟨_, _, _, _, _, here, run, sweep, -, set⟩ := at_.after_ran
  exact TcpTop.OwedFromPutOff.at_mtu.mpr
    (set ▸ OwedSince.ends start run here at_.reached tableClock ⟨at_.settles, at_.paths, startOwed⟩ sweep)

/-- **The hop of a connection that is put off after a poll had no link address** where the poll had nothing more to send. -/
theorem _root_.StackGlue.Poll.QuietAt.put_off_lacks (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (stood : Stood codeOffsets s n after next g r)
    {nm : TcpName} {c : Inc fictionet_interface_datagrams.IcmpMessage}
    (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu after.sockets.tcp.host next.base.mtu)
      (tcpNameId nm))
    (held : ¬ NotHeld s r (connectionPath r nm c).source) {a : _root_.Link.Nd.Ip6}
    (goes : GoesTo s r after.ifaceState.stack.last_now.val (connectionPath r nm c) a.toList)
    (unique : ∀ hop, GoesTo s r after.ifaceState.stack.last_now.val (connectionPath r nm c) hop → hop = a.toList) :
    HopLacks mid.ifaceState.stack a := by
  have ⟨_, _, _, named, reads, now_, _, same⟩ := current
  obtain ⟨-, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  obtain ⟨network, tos, local_, remote, octet, waits, -, away⟩ := (at_.owes_later stood).2.2.connection
    (TcpTop.PutOffOnly.at_mtu.mpr (stood.paths.waits _ stood.tcp_clock)) stood.with_.reached.tcp.1 put reads now_
  rw [same] at local_ remote
  unfold connectionPath at held goes unique
  rw [local_, remote, ← (stood.put_off_ends current put remote octet).1] at held goes unique
  exact path_lacks at_.after_quiet.hops stood ((at_.clockAfter.trans at_.clock.symm) ▸ waits) (fun _ => away) held goes unique

/-- **The hop of a reset left behind had no link address** there. -/
theorem reset_left_behind (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (stood : Stood codeOffsets s n after next g r) {q : QueuedReply} {a : _root_.Link.Nd.Ip6} {addressing : iface.Addressing}
    (still : Wants codeOffsets s r g addressing after.ifaceState.stack.last_now.val a.toList (.reset q))
    (sole : ∀ hop, Wants codeOffsets s r g addressing after.ifaceState.stack.last_now.val hop (.reset q) → hop = a.toList) :
    HopLacks mid.ifaceState.stack a := by
  obtain ⟨start, resets, later⟩ := at_.owes_later stood
  cases still with
  | reset st _ tail owed first held goes =>
    have source := held.resolve_right fun zero => reset_source stood owed first zero.1
    have unique hop there := sole hop (.reset st q tail owed first held there)
    obtain ⟨who, _, _, over, waits, away⟩ : ∃ who network tos, TcpTop.GoesOver network tos q ∧
        SegmentWaits mid.ifaceState.stack mid.ifaceState.stack.last_now who network tos ∧ (who = none → match network with
          | .V4 _ destination => Away4 destination
          | .V6 _ destination => Away6 destination) := by
      obtain ⟨_, _, over, waits, -, away⟩ | ⟨owed, over, put⟩ := later.first_reset start.offered
        stood.with_.reached.tcp.1 (stood.with_.records.tcpLog ▸ owed) first
      · exact ⟨none, _, _, over, waits, fun _ => away⟩
      · exact ⟨some owed, _, _, over, resets put, nofun⟩
    have path := reset_path over
    rw [path] at goes unique
    rw [show (endsOf q).1 = _ from congrArg FictionetSpec.Ip.Host.PathKey.source path] at source
    exact path_lacks at_.after_quiet.hops stood ((at_.clockAfter.trans at_.clock.symm) ▸ waits) away source goes unique

#print axioms StackGlue.Poll.QuietAt.put_off_lacks
#print axioms reset_left_behind

end StackAccept
