import StackProofs.Top.Glue.PollCursorFreshIpSpec
import StackProofs.Top.Glue.PollNativeIpArrivalClock
import StackProofs.Top.Glue.PollEntryAdmittedClockBundle

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes networkTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "BundleAt" => fun (guard : Option (StackDriven.IpState R MB → Prop)) =>
  AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
  r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
  r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial guard

variable {headerGuard : Option (StackDriven.IpState R MB → Prop)}

/-- The reached IP clock feeds the existing Link, IP, TCP and UDP chain
without changing either of its recorded histories. -/
def OuterChainInvAtIpFreshClock (bundle : BundleAt headerGuard) (tick : U64) (s : Layers) : Prop :=
  let _ := bundle
  ∃ history, ChainInv (networkTakes R MB) (transportsTakes Tcp Udp)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipTakes R MB)
        (fun s h => ∃ l, Rel₁ s l h) (IpRelAtFreshClock Rel₂ tick)))
    (PairInv ipUpRouted (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
    s history

theorem OuterChainInvAtIpFreshClock.of_ceiling
    {bundle : BundleAt headerGuard} {tick : U64} {s : Layers}
    (live : OuterChainInvAtIpCeiling bundle tick s)
    (ready : IpEgressClockReadyAt tick s.lower.upper) :
    OuterChainInvAtIpFreshClock bundle tick s := by
  obtain ⟨history, network, transports, ⟨raw, ⟨linkHistory, ipHistory, link, ⟨ip, _⟩, lowerFrame⟩, removed⟩,
    pair, outerFrame⟩ := live
  exact ⟨history, network, transports, ⟨raw, ⟨linkHistory, ipHistory, link, ⟨ip, ready⟩, lowerFrame⟩, removed⟩,
    pair, outerFrame⟩

theorem OuterChainInvAtIpFreshClock.to_ceiling
    {bundle : BundleAt headerGuard} {tick : U64} {s : Layers}
    (live : OuterChainInvAtIpFreshClock bundle tick s) :
    OuterChainInvAtIpCeiling bundle tick s := by
  obtain ⟨history, network, transports, ⟨raw, ⟨linkHistory, ipHistory, link, ip, lowerFrame⟩, removed⟩,
    pair, outerFrame⟩ := live
  exact ⟨history, network, transports,
    ⟨raw, ⟨linkHistory, ipHistory, link, ip.to_ceiling, lowerFrame⟩, removed⟩, pair, outerFrame⟩

/-- Use the clock on the IP state returned by the actual successful native
lower drain, including its equality to the joined IP state. -/
theorem OuterChainInvAtIpFreshClock.of_lower_drain
    {D : Type} {bundle : BundleAt headerGuard} {driver : device.Device D} {now : time.Instant}
    {before after : iface.InterfaceOf R MB} {dev outDev : D} {changed marked : Bool}
    {s : Layers} {control : Control} {rowOps : layer.Rows C (fictionet_layer_tcp.conn.Conn B G)}
    {sockets : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (drain : iface.egress.InterfaceOf.lower_drain driver before now dev changed =
      ok (true, after, outDev, marked))
    (ready : LowerStackReady before.stack) (bounded : before.stack.last_now.val < U64.max)
    (related : RelatedByRows rowOps after sockets control s)
    (live : OuterChainInvAtIpCeiling bundle before.stack.last_now s) :
    OuterChainInvAtIpFreshClock bundle before.stack.last_now s := by
  obtain ⟨clock, reached⟩ := IpPollClockReady.of_lower_drain_true drain ready bounded
  have state : s.lower.upper = after.stack.ip :=
    congrArg (fun q : Layers => q.lower.upper) related.2
  exact .of_ceiling live (by simpa only [state, clock] using reached.toIpEgressClockReadyAt)

section IpLaws

variable {E V X Y Z : Type} {r : Rfc E V X Y Z} {rd : PollIpReading V X Y Z}
variable {bound : Nat}
variable {back : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {backUp : PollIpRefusal → PollIpUp → Prop}
variable {Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop}
variable {sized : IpSend U32 Unit → Nat → Prop}
variable {sizedDown : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {al : Bool} {ev : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}

theorem IpAdmittedClockSpec.lawfulAtReachedClock
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev
      (some (fun s => Last6Fresh (liveRoutes6 s) s)))
    (tick : U64) (bounded : tick.val < U64.max) :
    Lawful (ipTakes R MB) (StackIpLessons.ipApi (ipMem R MB)) bound back backUp
      (IpRelAtFreshClock Rel tick) sized sizedDown (fun now => now = tick) (fun _ _ => False) (evidenceOk ev) :=
  spec.lawfulAtFresh tick bounded (fun ran ready => ready.of_arrive bounded ran)

theorem IpAdmittedClockSpec.answersAtReachedClock
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev
      (some (fun s => Last6Fresh (liveRoutes6 s) s)))
    (tick : U64) (bounded : tick.val < U64.max) :
    Answers (ipTakes R MB) backUp (IpRelAtFreshClock Rel tick)
      (fun now => now = tick) (evidenceOk ev) :=
  spec.answersAtFresh tick bounded (fun ran ready => ready.of_arrive bounded ran)

end IpLaws

#print axioms OuterChainInvAtIpFreshClock.of_lower_drain
#print axioms OuterChainInvAtIpFreshClock.to_ceiling
#print axioms IpAdmittedClockSpec.lawfulAtReachedClock
#print axioms IpAdmittedClockSpec.answersAtReachedClock

end StackGlue.Poll
