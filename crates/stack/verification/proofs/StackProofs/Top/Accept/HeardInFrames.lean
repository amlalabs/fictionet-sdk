import IpLayer.Top.Runs.HandsUp
import LayerRfc.TookArrivals
import LinkLayer.Top.Form.PacketOfFrame
import TcpLayer.Top.Calls.HeardInCall
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Glue.PollNetTraceReached

/-! # What TCP hears in a call came in frames

A call puts no more segments and ICMP errors on the record of a connection (`Heard`) than Link took frames in it
(`heard_le_frames`). Each layer's rules say what it takes and hands up in the call (`Kept.step`), and what a layer hands
up is what the next one was offered (`PublicCrossed`): TCP has it from IP, IP from as many packets
(`upwards_le_packets`), and Link from as many frames (`packets_le_frames`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpTop (Heard heard_in_call isUp)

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

/-- A packet for IP. -/
def isPacketUp {P : Type} : fictionet_interface_packets.ToIp P → Bool
  | .Packet (.Ipv4 ..) | .Packet (.Ipv6 ..) => true
  | _ => false

/-- What TCP hears in a call on one connection, IP handed up in it. -/
theorem heard_le_upwards (before : PublicReached p state m) (after : PublicReached p state' next)
    (follows : m.Follows seen next) (nm : Nat) :
    (subLog nm (toHostLog (TcpLayerTopJoin.project (PublicObservation.tcpSteps seen)))).countP (Heard ·.ev) ≤
      (handedUp (PublicObservation.ips seen)).countP isUp := by
  have kept := after.crossed.tcp
  rw [follows.base, follows.tcpLog, follows.tcpEvents] at kept
  refine ((heard_in_call before.crossed.tcp.below kept nm).trans (belows_le_arrivals _)).trans ?_
  obtain ⟨_, H, _, _, linked, merged, -⟩ := before.crossed.upper
  obtain ⟨_, H', _, _, linked', merged', -⟩ := after.crossed.upper
  have was := merged.arrivals_first
  have is := merged'.arrivals_first
  rw [← handedUp_eq linked.up] at was
  rw [← handedUp_eq linked'.up, follows.tcpEvents, follows.ipEvents, unlesson_append, handedUp_append,
    List.filter_append, arrivals_append, was] at is
  rw [List.append_cancel_left is]
  refine List.filter_sublist.countP_le.trans ?_
  rw [handedUp, ups_unlesson]
  exact (List.filter_sublist.filterMap _).countP_le

/-- What IP hands TCP or UDP in a call, Link handed IP in as many packets in it. -/
theorem upwards_le_packets (before : PublicReached p state m) (after : PublicReached p state' next)
    (follows : m.Follows seen next) : (handedUp (PublicObservation.ips seen)).countP isUp ≤
      (handedUp (PublicObservation.links seen)).countP isPacketUp := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := StackAcceptJoin.reached_ip before
  have kept := after.crossed.ip
  have lower := after.crossed.lower.linked.up
  rw [follows.base, follows.ipLog, follows.ipEvents] at kept
  obtain ⟨took, -, gave, -⟩ := before.crossed.ip.step kept
  obtain ⟨_, runs⟩ := kept.allowed
  rw [follows.linkEvents, follows.ipEvents, ups_append, came_append, List.map_append,
    before.crossed.lower.linked.up] at lower
  rw [handedUp_eq (List.append_cancel_left lower)]
  refine (handedUp_le (P := IpLayerTop.isUpward) (fun up out reads is => ?_) gave).trans
    ((IpLayerTop.upwards_le_packets at_.runsInit at_.inv.heldNone
    (IpLayerTop.ipNativeRoutedRfcIds4_allowed runs)).trans ?_)
  · rcases up with (_ | _) | _ <;> cases is <;> cases out <;> first | rfl | exact False.elim reads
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
    (fun t => by refine ⟨fun b is h => ?_, fun b is => ?_, fun b is => ?_⟩ <;> cases is; cases h) _ _).trans (belows_le_arrivals _)).trans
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

/-- **What TCP hears in a call on one connection, as many frames that Link took in the call brought.** -/
theorem heard_le_frames (before : PublicReached p state m) (after : PublicReached p state' next)
    (follows : m.Follows seen next) (nm : Nat) :
    (subLog nm (toHostLog (TcpLayerTopJoin.project (PublicObservation.tcpSteps seen)))).countP (Heard ·.ev) ≤
      (arrivals (PublicObservation.links seen)).length :=
  (heard_le_upwards before after follows nm).trans
    ((upwards_le_packets before after follows).trans (packets_le_frames before after follows))

end StackAccept
