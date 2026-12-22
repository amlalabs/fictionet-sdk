import StackProofs.Top.Glue.PollNativeIpAdmissionPass

/-! A native call that makes at most one owed message. Whatever it makes passes the
host's own check at the clock it is made at: its source is held, or taken in under
`any_ip` by a live route, or it is a group report from the unspecified address, and its
next hop is the one the host's routes give then. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- The octets of an IPv4 datagram: its protocol, its source and its destination. -/
structure Datagram4Of (protocol : Nat) (source destination : U32) (frame : StackBoundary.Frame) : Prop where
  protocol : FictionetSpec.Ip.v4Protocol frame.bytes = protocol
  source : wireSource4 frame.bytes = source
  destination : wireDestination4 frame.bytes = destination

/-- The octets of an ICMPv6 packet: its source and its destination. -/
structure Control6Of (source destination : U128) (frame : StackBoundary.Frame) : Prop where
  nextHeader : FictionetSpec.Ip.v6NextHeader frame.bytes = 58
  source : wireSource6 frame.bytes = source
  destination : wireDestination6 frame.bytes = destination

/-- From `host` to `after` the reading and the clock stay, and the ring holds what it
held, in its order, with at most one new message at its end. The check at this clock
keeps the new message as it is, and `about` says what it is. -/
structure IpAdmissionMade (mem : Mem) (view : IpAdmissionView) (about : StackBoundary.Frame → Prop)
    (host after : HostState) : Prop where
  reads : IpAdmissionReads mem after view
  clock : after.now = host.now
  ring : host.icmp.count.val + host.icmp.count.val ≤ Usize.max →
    ∀ frames : List StackBoundary.Frame, Owes mem host.icmp frames →
      after.icmp.count = host.icmp.count ∧
      (Owes mem after.icmp frames ∨
        ∃ frame, Owes mem after.icmp (frames ++ [frame]) ∧
          view.recheckBoth host.now frame = some frame ∧ about frame)

/-- With a name for each message: the old ones keep theirs, and a new one takes the
name given for it. -/
theorem IpAdmissionMade.named {Id : Type} {mem : Mem} {view : IpAdmissionView}
    {about : StackBoundary.Frame → Prop} {host after : HostState}
    (made : IpAdmissionMade mem view about host after)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (pending : List (Id × StackBoundary.Frame)) (owed : Owes mem host.icmp (pending.map Prod.snd))
    (given : Id) :
    Owes mem after.icmp (pending.map Prod.snd) ∨
      ∃ frame, Owes mem after.icmp ((pending ++ [(given, frame)]).map Prod.snd) ∧
        view.recheckBoth host.now frame = some frame ∧ about frame := by
  rcases (made.ring countBound _ owed).2 with same | ⟨frame, owes, kept, is⟩
  · exact .inl same
  · exact .inr ⟨frame, by rw [List.map_append]; exact owes, kept, is⟩

/-- A call that changes nothing makes nothing. -/
theorem IpAdmissionMade.none {mem : Mem} {view : IpAdmissionView} {about : StackBoundary.Frame → Prop}
    {host : HostState} (reads : IpAdmissionReads mem host view) : IpAdmissionMade mem view about host host :=
  ⟨reads, rfl, fun _ _ owed => ⟨rfl, .inl owed⟩⟩

/-- What is said of the new message can be weakened. -/
theorem IpAdmissionMade.mono {mem : Mem} {view : IpAdmissionView} {about about' : StackBoundary.Frame → Prop}
    {host after : HostState} (made : IpAdmissionMade mem view about host after)
    (weaker : ∀ frame, about frame → about' frame) : IpAdmissionMade mem view about' host after :=
  ⟨made.reads, made.clock, fun countBound frames owed =>
    ⟨(made.ring countBound frames owed).1, (made.ring countBound frames owed).2.imp id
      fun ⟨frame, owes, kept, is⟩ => ⟨frame, owes, kept, weaker frame is⟩⟩⟩

/-- The rate limits do not count: a call made on a host with other limits made the same. -/
theorem IpAdmissionMade.of_limits {mem : Mem} {view : IpAdmissionView} {about : StackBoundary.Frame → Prop}
    {host after : HostState} {limit limit4 : icmp.Limit}
    (made : IpAdmissionMade mem view about { host with limit := limit, limit4 := limit4 } after) :
    IpAdmissionMade mem view about host after :=
  ⟨made.reads, made.clock, made.ring⟩

theorem IpAdmissionReads.limits {mem : Mem} {view : IpAdmissionView} {host : HostState}
    (reads : IpAdmissionReads mem host view) (limit limit4 : icmp.Limit) :
    IpAdmissionReads mem { host with limit := limit, limit4 := limit4 } view :=
  ⟨reads.config, reads.stored, reads.redirect4, reads.addresses4, reads.addresses6, reads.routes4,
    reads.routes6⟩

#print axioms IpAdmissionMade.named

end StackGlue.Poll
