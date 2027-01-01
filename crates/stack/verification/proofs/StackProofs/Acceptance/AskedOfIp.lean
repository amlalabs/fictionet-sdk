import LinkLayer.Top.Mtu.Ipv6Up
import StackProofs.Acceptance.WholeStack
import StackProofs.Lemmas.MergeDowns
import StackProofs.Lemmas.TookMem
import TcpLayer.Top.Join.UndialledPeer

/-! # What the transports asked IP to send

A SEND that IP took is a segment on TCP's log, which IP did not refuse, or a datagram that UDP took from the program
(`Crossed.asked`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open RfcFormIpReading (ipWire ipAddrOf)
open TcpProtoSpec.HostCalls (CallsEv tcpToAddr tcpOcts tcpReading)
open TcpLayerTopJoin (project IsRefused segmentsOf)

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {r : Records}

theorem tcpOcts_eq (l : List U8) : tcpOcts l = ipWire l :=
  List.map_congr_left fun b _ => UInt8.toNat_inj.mp (UInt8.toNat_ofNat_of_lt' b.hBounds)

/-- What a record handed down, one event of the log made, and the two agree on `mark`. -/
private theorem of_made {A E D B : Type} {R : A → D → Prop} {mark : A → B} {f : E → List D} {q : E → B} {l : List E}
    {units : List A} (read : List.Forall₂ R units (l.flatMap f)) (same : units.map mark = l.flatMap fun e => (f e).map fun _ => q e)
    {a : A} (there : a ∈ units) :
    ∃ e ∈ l, ∃ d ∈ f e, R a d ∧ mark a = q e := by
  induction l generalizing units with
  | nil => cases read; cases there
  | cons e l ih =>
    rw [List.flatMap_cons] at read same
    have here := List.forall₂_take_append _ _ _ read
    have later := List.forall₂_drop_append _ _ _ read
    rw [← List.take_append_drop (f e).length units] at same there
    rw [List.map_append] at same
    obtain ⟨one, others⟩ := List.append_inj same (by simpa using here.length_eq)
    rcases List.mem_append.mp there with there | there
    · obtain ⟨d, made, reads⟩ := LinkMtu.forall₂_mem_left here there
      obtain ⟨_, -, is⟩ := List.mem_map.mp (one ▸ List.mem_map_of_mem (f := mark) there)
      exact ⟨e, .head _, d, made, reads, is.symm⟩
    · obtain ⟨e, inside, rest⟩ := ih later others there
      exact ⟨e, .tail _ inside, rest⟩

/-- A unit of TCP is a segment on its log. -/
private theorem Crossed.segment_of_unit (crossed : Crossed o s r) {rq octets} (down : .down (.unit rq octets) ∈ r.tcpEvents) :
    TcpLayerTopJoin.GoesTo (project r.tcpLog) (tcpToAddr rq.destination)
      (RfcFormIpReading.ipSendOf rq (ipWire octets)).payload := by
  obtain ⟨e, logged, d, made, reads, sent⟩ := of_made (mark := isRequest) crossed.tcp.down crossed.segments
    (List.mem_filterMap.mpr ⟨_, down, rfl⟩)
  cases e with
  | base e =>
    refine ⟨e, List.mem_flatMap.mpr ⟨_, logged, List.mem_singleton_self e⟩, fun refused => ?_, ?_⟩
    · have sent : e.below.any isRefusal = false := sent.symm
      cases e with
      | unsentSeg _ _ _ _ why => cases why <;> cases sent
      | pathLimited => cases sent
      | _ => exact refused
    · rcases d with ⟨_, _, _ | _⟩ | ⟨_, _, _⟩ <;> try exact reads.elim
      · obtain ⟨-, to_, -, bare, -, -, -, -, -, bytes⟩ := reads
        exact ⟨_, List.mem_filterMap.mpr ⟨_, made, by rw [IpLayerTop.ipSendOf_payload bare, to_, ← tcpOcts_eq, bytes]⟩⟩
      · obtain ⟨-, to_, -, bare, -, -, bytes⟩ := reads
        exact ⟨_, List.mem_filterMap.mpr ⟨_, made, by rw [IpLayerTop.ipSendOf_payload bare, to_, ← tcpOcts_eq, bytes]⟩⟩
  | _ => cases made

/-- **A SEND that IP took is a segment on TCP's log or a datagram that UDP took from the program.** -/
theorem Crossed.asked (crossed : Crossed o s r) {req : FictionetSpec.Ip.Host.Send}
    (asked : .send req ∈ r.ipLog.flatMap (IpLayerTop.ipNativeRoutedAbove s.ip)) :
    (∃ to_, req.destination = ipAddrOf to_ ∧ TcpLayerTopJoin.GoesTo (project r.tcpLog) (tcpToAddr to_) req.payload) ∨
      ∃ d ∈ acceptedIn r.udpLog, req.destination = ipAddrOf d.to_.remote.address := by
  obtain ⟨w, told, _, is⟩ | is := mem_tookAbove (crossed.lower.upper.above ▸ asked)
  swap
  · cases Option.mem_some.mp is
  cases w with
  | unit rq octets =>
    cases is
    obtain ⟨H, linked, merged, -⟩ := crossed.upper
    obtain ⟨item, down, is⟩ := StackJoinParts.down_of_above linked (List.mem_filter.mpr ⟨mem_aboves.mp told, rfl⟩)
    obtain ⟨_, _, rfl, -⟩ | ⟨own, rfl, handed⟩ := StackJoinParts.Merge.down merged down
    · cases is
    cases own <;> cases is
    refine handed.imp (fun down => ⟨_, rfl, crossed.segment_of_unit down⟩) fun down => ?_
    obtain ⟨⟨_, _⟩, _, d, at_, finishes⟩ := LinkMtu.forall₂_mem_left crossed.datagrams.ends.flip
        (List.mem_filter.mpr ⟨down, rfl⟩)
    refine ⟨d, List.mem_of_getElem? at_, ?_⟩
    cases finishes with
    | sent asks => exact congrArg ipAddrOf asks.destination
    | reported _ _ _ here | refused _ _ here => rcases here with is | is <;> cases is
  | refusal why =>
    rcases why with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | _ <;> cases is
  | call q => cases q <;> cases is
  | _ => cases is

end StackAccept
