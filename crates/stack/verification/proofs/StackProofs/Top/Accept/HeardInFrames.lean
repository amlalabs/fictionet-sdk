import IpLayer.Top.Runs.HandsUpLink
import LayerRfc.TookArrivals
import LinkLayer.Top.Form.PacketOfFrame
import TcpLayer.Top.Calls.HeardInCall
import TcpLayer.Top.Calls.HeardOfPair
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Glue.PollNetTraceReached

/-! # What TCP hears in a call came in frames, or from inside the host

A call puts no more segments and hard ICMP errors on the record of a dial (`Heard`) than Link took frames in it, unless one of them
crossed inside the host (`heard_le_frames`). Each layer's rules say what it takes and hands up in the call (`Kept.step`), and what a
layer hands up is what the next one was offered (`PublicCrossed`): TCP has it from IP, IP from as many packets
(`upwards_le_packets`), and Link from as many frames (`packets_le_frames`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpTop (Heard CameFor)

set_option autoImplicit false

namespace StackAccept

section Crossing

variable {Bl Ab Rq Rd Rf Ur Q A N Ab' Rq' Ur' Q' A' : Type}

/-- The records among what a layer handed up. -/
def handedUp (h : List (Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)) : List Ab :=
  (ups h).filterMap fun | .record x => some x | _ => none

theorem handedUp_append (h h' : List (Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    handedUp (h ++ h') = handedUp h ++ handedUp h' := by simp [handedUp]

/-- What the lower layer handed up is what was offered to the upper one. -/
theorem handedUp_eq {h₁ : List (Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)} {h₂ : List (Calls.Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)}
    (linked : ups h₁ = (came h₂).map Calls.Took.told) : handedUp h₁ = arrivals h₂ := by
  rw [handedUp, linked, List.filterMap_map, came, arrivals, List.filterMap_filterMap]
  congr 1; funext e; cases e <;> rfl

/-- The records of a kind that a layer handed up are no more than its rules gave of that kind. -/
theorem handedUp_le {Out : Type} {R : Told Ab A N → Out → Prop} {K : Ab → Bool} {P : Out → Bool}
    (kind : ∀ x o, R (.record x) o → K x = true → P o = true) {h : List (Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {outs : List Out} (gave : List.Forall₂ R (ups h) outs) :
    (handedUp h).countP K ≤ outs.countP P := by
  unfold handedUp
  generalize ups h = told at gave
  induction gave with
  | nil => exact Nat.le_refl _
  | @cons t o _ _ reads _ ih =>
    cases t with
    | record x =>
      change (x :: _).countP K ≤ _
      rw [List.countP_cons, List.countP_cons]
      refine Nat.add_le_add ih ?_
      by_cases is : K x = true <;> simp [is, kind x o reads]
    | _ => exact ih.trans (List.countP_cons ▸ Nat.le_add_right ..)

end Crossing

open StackGlue.Poll

variable {p : PublicProfile} {state state' : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {K : TcpProtoSpec.Bytes → Prop}

/-- The record is for TCP: a segment for the connection between the two sockets, with octets that are as `K` says, or a hard ICMP
error. -/
def ForDial (pair : Lookup.Pair AddressesRoutes.Address) (x : PollIpUp) (K : TcpProtoSpec.Bytes → Prop := fun _ => True) : Prop :=
  StackHeadlineJoin.ipUpRouted.protocol x = ok fictionet_layer_tcp.PROTOCOL ∧ CameFor pair (tcpReading.below [] (.record x)) K

/-- A packet for IP. -/
def isPacketUp {P : Type} : fictionet_interface_packets.ToIp P → Bool
  | .Packet (.Ipv4 ..) | .Packet (.Ipv6 ..) => true
  | _ => false

open Classical in
/-- What TCP hears in a call on the connection of an active OPEN, IP handed up for it in the call. -/
theorem heard_le_upwards [DecidablePred K] (before : PublicReached p state m) (after : PublicReached p state' next)
    (follows : m.Follows seen next) {nm t : Nat} {ends : Option (Lookup.Pair AddressesRoutes.Address)}
    {pair : Lookup.Pair AddressesRoutes.Address} {b : Bool} {route : Option (List Nat)}
    (opened : .conn nm ⟨ends, some (.active pair.localSocket.port pair.remoteSocket),
      .entry (.user t (.openActive (some pair.localSocket.address) b route))⟩ ∈
        toHostLog (TcpLayerTopJoin.project next.tcpLog)) :
    (subLog nm (toHostLog (TcpLayerTopJoin.project (PublicObservation.tcpSteps seen)))).countP (Heard ·.ev K) ≤
      (handedUp (PublicObservation.ips seen)).countP (ForDial pair · K) := by
  have rel := after.tcp.1
  have kept := after.crossed.tcp
  rw [follows.tcpLog] at rel opened
  refine (TcpTop.heard_le_came rel opened).trans ?_
  rw [follows.base, follows.tcpLog, follows.tcpEvents] at kept
  rw [← TcpLayerTopJoin.base_below (config := m.base.tcpCfg) (deviceMtu := m.base.mtu) (key := m.base.tcpKey)
    (cookieKey := m.base.cookieKey), (before.crossed.tcp.step kept).1]
  refine ((took_le_belows (P := (CameFor pair · K)) (R := fun x => decide (CameFor pair (tcpReading.below [] (.record x)) K))
    (fun _ _ h => decide_eq_true h) (fun _ f h => by cases f <;> exact h)
    (fun t => by refine ⟨fun b is h => ?_, fun b is h => ?_, fun b is h => ?_⟩ <;> cases is <;> exact h) _ _).trans (belows_le_arrivals _)).trans ?_
  obtain ⟨_, H, _, _, linked, merged, -⟩ := before.crossed.upper
  obtain ⟨_, H', _, _, linked', merged', -⟩ := after.crossed.upper
  have was := merged.arrivals_first
  have is := merged'.arrivals_first
  rw [← handedUp_eq linked.up] at was
  rw [← handedUp_eq linked'.up, follows.tcpEvents, follows.ipEvents, unlesson_append, handedUp_append,
    List.filter_append, arrivals_append, was] at is
  rw [List.append_cancel_left is, List.countP_filter, handedUp, ups_unlesson]
  refine (List.filter_sublist.filterMap _).countP_le.trans (List.countP_mono_left fun x _ both => ?_)
  exact decide_eq_true (and_comm.mp (by simpa using both))

/-- An event inside the host handed TCP one of these. -/
def HandedInside (c₀ : fictionet_layer_ip.Config) (events : List IpLayerTop.IpNativeRoutedEv)
    (pair : Lookup.Pair AddressesRoutes.Address) (K : TcpProtoSpec.Bytes → Prop := fun _ => True) : Prop :=
  ∃ now ev taken x u, .inHost now ev taken ∈ events ∧ u ∈ IpLayerTop.ipEvolvedUp c₀ (.normal ev) ∧
    RfcFormIpReading.ipReading.up (.record x) u ∧ ForDial pair x K

theorem HandedInside.mono {c₀ : fictionet_layer_ip.Config} {part whole : List (PublicObservation p)}
    {pair : Lookup.Pair AddressesRoutes.Address} (within : part ⊆ whole) :
    HandedInside c₀ (PublicObservation.ipSteps part) pair K → HandedInside c₀ (PublicObservation.ipSteps whole) pair K :=
  fun ⟨now, ev, taken, x, u, there, rest⟩ => ⟨now, ev, taken, x, u, List.filterMap_subset _ within there, rest⟩

open Classical in
/-- What IP hands TCP for a dial in a call, Link handed IP in as many packets in it, unless some of it crossed inside the host. -/
theorem upwards_le_packets (before : PublicReached p state m) (after : PublicReached p state' next)
    (follows : m.Follows seen next) {pair : Lookup.Pair AddressesRoutes.Address}
    (outside : ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps seen) pair K) :
    (handedUp (PublicObservation.ips seen)).countP (ForDial pair · K) ≤
      (handedUp (PublicObservation.links seen)).countP isPacketUp := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := StackAcceptJoin.reached_ip before
  obtain ⟨_, _, _, _, _, _, last⟩ := StackAcceptJoin.reached_ip after
  have whole := last.control.crossed.whole
  have kept := after.crossed.ip
  have lower := after.crossed.lower.linked.up
  rw [follows.ipLog] at whole
  rw [follows.base, follows.ipLog, follows.ipEvents] at kept
  obtain ⟨took, -, gave, -⟩ := before.crossed.ip.step kept
  obtain ⟨_, runs⟩ := kept.allowed
  rw [follows.linkEvents, follows.ipEvents, ups_append, came_append, List.map_append,
    before.crossed.lower.linked.up] at lower
  rw [handedUp_eq (List.append_cancel_left lower)]
  refine (handedUp_le (P := fun u => decide (∃ x, RfcFormIpReading.ipReading.up (.record x) u ∧ ForDial pair x K))
    (fun x _ reads is => decide_eq_true ⟨x, reads, of_decide_eq_true is⟩) gave).trans
    ((IpLayerTop.upwards_le_link (fun u is => ?_) at_.runsInit at_.inv.heldNone
      (IpLayerTop.ipNativeRoutedRfcIds4_allowed runs) (fun e inside => whole e (List.mem_append_right _ inside))
      fun now ev taken inside u up => decide_eq_false fun ⟨x, reads, is⟩ =>
        outside ⟨now, ev, taken, x, u, inside, up, reads, is⟩).trans ?_)
  · obtain ⟨x, reads, -, is⟩ := of_decide_eq_true is
    rcases x with (_ | _) | _ <;> cases u <;> first | rfl | exact False.elim reads
  · change ((PublicObservation.ipSteps seen).flatMap
      (IpLayerTop.ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix).below).countP IpLayerTop.isPacket ≤ _
    rw [took]
    refine (took_le_belows (P := (IpLayerTop.isPacket · = true)) (R := isPacketUp) (fun _ x h => ?_)
      (fun _ _ h => by cases h)
      (fun t => by refine ⟨fun b is h => ?_, fun b is h => ?_, fun b is h => ?_⟩ <;> cases is) _ _).trans (belows_le_arrivals _)
    rcases x with (_ | _ | _) | _ | _ | _ <;> first | rfl | cases h

/-- What Link's rules took off the device in a call, it read in the call. -/
theorem frames_le_read (before : PublicReached p state m) (after : PublicReached p state' next)
    (follows : m.Follows seen next) :
    ((PublicObservation.linkSteps seen).flatMap (LinkLayerForm.linkConfigRfc m.base.linkCfg).below).countP LinkLayerForm.isFrame ≤
      (arrivals (PublicObservation.links seen)).length := by
  have was := before.crossed.lower.lower
  have kept := after.crossed.lower.lower
  rw [follows.base, follows.linkLog, follows.linkEvents] at kept
  rw [m.base.linkRfc] at was kept
  rw [(was.step kept).1]
  exact ((took_le_belows (P := (LinkLayerForm.isFrame · = true)) (R := fun _ => true) (fun _ _ _ => rfl)
    (fun _ _ h => by cases h)
    (fun t => by refine ⟨fun b is h => ?_, fun b is => ?_, fun b is => ?_⟩ <;> cases is; cases h) _ _).trans
    (belows_le_arrivals _)).trans
    List.countP_le_length

/-- The packets Link hands IP in a call came in as many frames that Link took in it. -/
theorem packets_le_frames (before : PublicReached p state m) (after : PublicReached p state' next)
    (follows : m.Follows seen next) : (handedUp (PublicObservation.links seen)).countP isPacketUp ≤
      (arrivals (PublicObservation.links seen)).length := by
  have was := before.crossed.lower.lower
  have kept := after.crossed.lower.lower
  rw [follows.base, follows.linkLog, follows.linkEvents] at kept
  rw [m.base.linkRfc] at was kept
  obtain ⟨-, -, gave, -⟩ := was.step kept
  refine (handedUp_le (P := LinkLayerForm.isIp) (fun up out reads is => ?_) gave).trans
    ((LinkLayerForm.packets_le_frames kept.allowed).trans (frames_le_read before after follows))
  rcases up with (_ | _ | _) | _ | _ | _ <;> cases is <;> subst reads <;> rfl

/-- **What TCP hears in a call on the connection of an active OPEN**, as many frames that Link took in the call brought, unless
some of it crossed inside the host. -/
theorem heard_le_frames [DecidablePred K] (before : PublicReached p state m) (after : PublicReached p state' next)
    (follows : m.Follows seen next) {nm t : Nat} {ends : Option (Lookup.Pair AddressesRoutes.Address)}
    {pair : Lookup.Pair AddressesRoutes.Address} {b : Bool} {route : Option (List Nat)}
    (opened : .conn nm ⟨ends, some (.active pair.localSocket.port pair.remoteSocket),
      .entry (.user t (.openActive (some pair.localSocket.address) b route))⟩ ∈
        toHostLog (TcpLayerTopJoin.project next.tcpLog))
    (outside : ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps seen) pair K) :
    (subLog nm (toHostLog (TcpLayerTopJoin.project (PublicObservation.tcpSteps seen)))).countP (Heard ·.ev K) ≤
      (arrivals (PublicObservation.links seen)).length :=
  (heard_le_upwards before after follows opened).trans
    ((upwards_le_packets before after follows outside).trans (packets_le_frames before after follows))

end StackAccept
