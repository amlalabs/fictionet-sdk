import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTurns
import StackProofs.Top.Glue.PollEgressKept
import StackProofs.Top.Glue.PollReceiveUpperEffects

/-! # The pull phase and the egress loop keep every UDP reservation -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic => `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

theorem udpPullPhase_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {s s' : ifaceOn! lm im} {before after : Socks} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s before = ok (quiet, s', after)) :
    UdpTableAged udp before.udp after.udp := by
  have drain : ∀ {start ip out tick} {b : Socks},
      StackEffect.DrainRun (lm := lm) (im := im) (socketUpper tcp udp) tick start ip b out →
      UdpTableAged udp b.udp out.2.2.udp := by
    intro start ip out tick b run
    induction run with
    | stop => exact .refl _
    | taken _ told _ ih => exact (udpSocketUnblocked_aged storage told).trans ih
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
      have first := match failure, handed with
        | none, h => by cases Library.ok_inj h; exact UdpTableAged.refl _
        | some _, h => udpSocketFailedV6_aged storage h
      exact (first.trans (udpSocketUnblocked_aged storage told)).trans ih
  have maintain : ∀ {changed} {st : stackOn! lm im} {mid : Socks},
      Stack.poll_maintenance_now lm.mem im.mem (socketUpper tcp udp) s.stack before = ok (changed, st, mid) →
      UdpTableAged udp before.udp mid.udp := by
    intro changed st mid run
    rw [poll_maintenance_now_eq] at run
    obtain ⟨⟨_, m1⟩, drained, run⟩ := Library.bind_ok_inv run
    obtain ⟨m2, pulled, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have same_ := Library.ok_inj run
    simp only [Prod.mk.injEq] at same_
    obtain ⟨_, _, rfl⟩ := same_
    have first : UdpTableAged udp before.udp m1.udp := by
      split at drained
      · unfold Stack.drain_link_up at drained
        obtain ⟨⟨l, i, last⟩, ran, drained⟩ := Library.bind_ok_inv drained
        pop drained; cases (Library.ok_pair_inj drained).2
        exact drain
          ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) s.stack.link s.stack.ip before s.stack.last_now (l, i, m1)).1 ran)
      · cases (Library.ok_pair_inj drained).2; exact .refl _
    obtain ⟨_, reports, rest⟩ := StackEffect.socketSet_pull_transports_iff.mp pulled
    obtain ⟨_, _, _, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp reports
    rcases rest with ⟨_, _, rfl⟩ | ⟨_, _, _, all, rfl⟩
    · exact first
    · exact first.trans (udpPullAll_aged storage entriesLaw all)
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, mid⟩, maintained, _⟩ := Library.bind_ok_inv native
  have first := maintain maintained
  rw [pull_phase_eq tcp udp s before maintained] at run
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, _, rfl⟩ := run; exact first
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needs, -, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run; exact first
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨_, synced, run⟩ := Library.bind_ok_inv run
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      exact first.trans (udpSyncSlow_aged storage synced)

variable {driver : device.Device D} {now : fictionet_core.Time}

/-- The whole egress loop, resumed as often as it asks. -/
theorem udpEgressLoop_aged {isIp udpEmpty : Bool} (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {start out : State}
    {before changed : Bool} (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    UdpTableAged udp start.sockets.udp out.sockets.udp :=
  (EgressKept.of_udp (Kept := UdpTableAged udp start.sockets.udp)
    { tcpStep := fun kept step => kept.trans (udpTcpStep_aged storage entriesLaw step)
      udpStep := fun kept step => kept.trans (udpStep_aged storage entriesLaw step) }
    (fun kept ⟨call⟩ => kept.trans (udpReceiveUpper_aged storage entriesLaw (StackEffect.Tx.SettlesInside.of_due call).heard))
    (fun kept above => kept.trans (udpSocketUnblocked_aged storage above))
    (fun kept ran => kept.trans (udpPullPhase_aged storage entriesLaw ran))).loop (.refl _) run

end StackGlue.Poll
