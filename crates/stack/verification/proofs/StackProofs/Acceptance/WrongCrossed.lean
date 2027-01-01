import StackProofs.Acceptance.Rules

/-! # Two units that change places on the record

The host has a route to one peer and none to another. In one poll it hands IP two units: IP refuses the one to the far peer
and sends the other. The record above says it the other way round, so that no rule reads the octets that went out. Each list of
the record is right by itself (`TakenInOrder`, `Joins`), and `Crossed` refuses them together: a segment that went as
refused for want of a route, or as too large for the path, and a refusal of UDP's datagram that TCP takes for its own segment.

`TakenInOrder` and `Joins` are not all of `Crossed`: that `rfc/tcp` allows these logs is not shown. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack Machines Machines.Calls
open fictionet_interface_datagrams (IpSend Leading)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopJoin

set_option autoImplicit false

namespace StackAccept

/-- TCP's log took the refusals that came and made the units that went down, each list in its order. -/
structure TakenInOrder (o : Offsets) (s : Settings) (r : Records) : Prop where
  below : r.tcpLog.flatMap (tcpRules o s).below = tookBelow tcpReadingWithSettle [] r.tcpEvents
  down : List.Forall₂ tcpReadingWithSettle.down (downs r.tcpEvents) ((tcpRules o s).madeDown r.tcpLog)

/-- What IP took and answered is what the transports handed down and heard, each list in its order. -/
def Joins (r : Records) : Prop :=
  ∃ H, LinkedRecords (unlesson isLesson isLessonAnswer r.ipEvents) H ∧
    Merge byProtocol 6#u8 17#u8 H r.tcpEvents (passedIn r.udpLog)

/-- `tx`, on a connection of the addresses `pair`, as the unit it goes down as. -/
def unitOf (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore) : HostForm.Down :=
  .conn pair.localSocket.address pair.remoteSocket.address (.segment tx.bytes tx.ect tx.dontFragment more)

variable {o : Offsets} {s : Settings} {nm t limit : Nat} {near far : Lookup.Pair Address} {syn other : Tx} {more : SendMore}
  {toNear toFar : IpSend U32 Leading} {octets : List U8} {size : U32}

/-- IP refused the SYN to `far` and sent `octets` to `near`. TCP's log has the SYN as sent, and `said` of the other. -/
def swapped (nm : Nat) (far : Lookup.Pair Address) (syn : Tx) (more : SendMore) (toNear toFar : IpSend U32 Leading)
    (octets : List U8) (why : fictionet_interface_datagrams.SendRefusal)
    (said : CallsEv fictionet_interface_datagrams.IcmpMessage) : Records where
  tcpLog := [.base (.host (.conn nm ⟨some far, none, .entry (.sent syn more)⟩)), .base said]
  tcpEvents := [.down (.request toFar), .unsent why, .down (.unit toNear octets)]
  ipEvents := [.above (.request toFar), .up (.never why), .above (.unit toNear octets)]

theorem swapped_joins {why : fictionet_interface_datagrams.SendRefusal} {said} :
    Joins (swapped nm far syn more toNear toFar octets why said) :=
  ⟨_, ⟨rfl, rfl⟩, .first _ .nil (by simp)⟩

/-- The segment that went is on the record as refused for want of a route. -/
def swappedRoute (nm : Nat) (near far : Lookup.Pair Address) (syn other : Tx) (more : SendMore) (toNear toFar : IpSend U32 Leading)
    (octets : List U8) : Records :=
  swapped nm far syn more toNear toFar octets .NoRoute (.unsentSeg nm near other more (.refused .noRoute) false)

theorem swappedRoute_taken (first : tcpReading.down (.request toFar) (unitOf far syn more))
    (second : tcpReading.down (.unit toNear octets) (unitOf near other more)) :
    TakenInOrder o s (swappedRoute nm near far syn other more toNear toFar octets) :=
  ⟨rfl, .cons first (.cons second .nil)⟩

/-- **A host whose record has the segment that went out as refused, and the refused SYN as sent, is refused.** -/
theorem swappedRoute_refuted : ¬ Crossed o s (swappedRoute nm near far syn other more toNear toFar octets) := fun crossed =>
  absurd (show [true, false] = [false, true] from crossed.segments) (by decide)

/-- The segment that went is on the record as too large for the path. -/
def swappedPath (nm t : Nat) (size : U32) (near far : Lookup.Pair Address) (syn other : Tx) (more : SendMore)
    (toNear toFar : IpSend U32 Leading) (octets : List U8) : Records :=
  swapped nm far syn more toNear toFar octets (.TooLarge size) (.pathLimited nm near t size.val other more false)

theorem swappedPath_taken (first : tcpReading.down (.request toFar) (unitOf far syn more))
    (second : tcpReading.down (.unit toNear octets) (unitOf near other more)) :
    TakenInOrder o s (swappedPath nm t size near far syn other more toNear toFar octets) :=
  ⟨rfl, .cons first (.cons second .nil)⟩

/-- **The same with a segment that the record has as too large for the path is refused.** -/
theorem swappedPath_refuted : ¬ Crossed o s (swappedPath nm t size near far syn other more toNear toFar octets) := fun crossed =>
  absurd (show [true, false] = [false, true] from crossed.segments) (by decide)

/-- IP refused UDP's datagram and sent TCP's segment. TCP took the refusal, and UDP heard nothing. -/
def swappedUdp (nm : Nat) (near : Lookup.Pair Address) (other : Tx) (more : SendMore) (toNear toFar : IpSend U32 Leading)
    (octets : List U8) : Records where
  tcpLog := [.base (.unsentSeg nm near other more (.refused .noRoute) false)]
  tcpEvents := [.down (.unit toNear octets), .unsent .NoRoute]
  udpLog := [.ordinary (.down (.request toFar))]
  ipEvents := [.above (.request toFar), .up (.never .NoRoute), .above (.unit toNear octets)]

theorem swappedUdp_joins : Joins (swappedUdp nm near other more toNear toFar octets) :=
  ⟨_, ⟨rfl, rfl⟩, .first _ (.second _ .nil (by simp)) (by simp)⟩

theorem swappedUdp_taken (goes : tcpReading.down (.unit toNear octets) (unitOf near other more)) :
    TakenInOrder o s (swappedUdp nm near other more toNear toFar octets) :=
  ⟨rfl, .cons goes .nil⟩

/-- **A host whose TCP takes the refusal of UDP's datagram for its own segment, which went out, is refused.** -/
theorem swappedUdp_refuted : ¬ Crossed o s (swappedUdp nm near other more toNear toFar octets) := fun crossed =>
  crossed.answered.1

/-- The right record of the same poll: the SYN to `far` is the one refused, and the segment that went is on the log as sent. -/
def rightRoute (nm : Nat) (near far : Lookup.Pair Address) (syn other : Tx) (more : SendMore) (toNear toFar : IpSend U32 Leading)
    (octets : List U8) : Records :=
  { swappedRoute nm near far syn other more toNear toFar octets with
    tcpLog := [.base (.unsentSeg nm far syn more (.refused .noRoute) true),
      .base (.host (.conn nm ⟨some near, none, .entry (.sent other more)⟩))] }

theorem right_segments : (downs (rightRoute nm near far syn other more toNear toFar octets).tcpEvents).map isRequest =
      (rightRoute nm near far syn other more toNear toFar octets).tcpLog.flatMap fun e =>
        ((tcpRules o s).down e).map fun _ => ((tcpRules o s).below e).any isRefusal := rfl

theorem right_answered : Answered (rightRoute nm near far syn other more toNear toFar octets).tcpEvents := trivial

end StackAccept
