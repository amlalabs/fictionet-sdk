import LinkLayer.Top.Form.PacketsUp
import StackProofs.Top.Accept.GotGave
import StackProofs.Top.Accept.RefusedAskedFor
import StackProofs.Top.Accept.SentTold
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.TcpRowKnown
import StackProofs.Top.Accept.UdpUnused
import StackProofs.Top.Glue.PollNetTraceOwnMessage
import StackProofs.Top.Glue.PollUdpReadySent
import TcpLayer.Top.Calls.LongSegmentSent

/-! # Why a long frame was asked for

`refused_cause` has the conclusion of `CallShows.cause`, for one call, from what stands before it. A long frame
is around a unit of IP, UDP or TCP that was ready in the call (`refused_asked_for`):

* a long message of IP answers a packet, which came with a frame: on record before the call, or read in it;
* UDP has a datagram ready only when the program sent one, on a socket it was given;
* a long segment has octets of a connection, which is of a socket the program gave octets or of one it left.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls StackGlue.Poll
open TcpLayerTopInv (SlotSome slotRecordId)
open TcpLayerTopJoin (NameSent project)

set_option autoImplicit false

namespace StackAccept

section Point

variable {p : PublicProfile} {start state : p.State} {m₀ m : PublicModel p} {read : List (List U8)}

/-- The frame of a packet IP got came before the call, or the call read it. -/
private theorem packet_frame (point : LoopPoint p start m₀ read state m) {packet}
    (got : .below (.Packet packet) ∈ m.ipEvents) : ∃ frame, frame ∈ cameIn m₀.linkEvents ∨ frame ∈ read := by
  obtain ⟨_, _, seen⟩ := point.seen
  have crossed := point.reached.crossed.lower
  have kept := crossed.lower
  rw [m.base.linkRfc] at kept
  obtain ⟨w, came⟩ := LinkLayerForm.packet_up_frame_came kept
    (StackJoinParts.handed_up_of_came crossed.linked (List.mem_filterMap.mpr ⟨_, got, rfl⟩))
  refine ⟨w.bytes.val, ?_⟩
  rw [seen.follows.linkEvents] at came
  refine (List.mem_append.mp came).imp (fun old => ?_) fun new => ?_
  · exact List.mem_filterMap.mpr ⟨.came w.bytes.val, List.mem_filterMap.mpr ⟨_, old, rfl⟩, rfl⟩
  · have passed : .received w.bytes.val ∈ linkDeviceFrames _ := List.mem_filterMap.mpr ⟨_, new, rfl⟩
    rw [seen.frames] at passed
    obtain ⟨e, inside, is⟩ := List.mem_filterMap.mp passed
    cases e with
    | received frame =>
      rw [← LinkDeviceFrame.received.inj (Option.some.inj is)]
      exact seen.device frame (List.mem_filterMap.mpr ⟨_, inside, rfl⟩)
    | _ => cases is

/-- A datagram UDP has ready in the call was sent before it. -/
private theorem datagram_sent (point : LoopPoint p start m₀ read state m) {now : U64} {unit after}
    (ready : (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare
      state.sockets.udp.udp now = ok (some unit, after)) : m₀.udp.log.sends ≠ [] := by
  obtain ⟨_, _, seen⟩ := point.seen
  have sent := point.reached.udp_ready_sent ready
  rwa [seen.follows.udpLog, PublicUdpLog.sends_append, seen.quiet.noSend, List.append_nil] at sent

/-- A long segment ready in the call is of a row that had a connection before it, with octets given. -/
private theorem segment_sent (point : LoopPoint p start m₀ read state m) (reached : PublicReached p start m₀)
    {now : U64} {unit after}
    (ready : (StackHeadlineJoin.tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.prepare
      state.sockets.tcp.host now = ok (some unit, after)) (long : 60 < unit.len.val) :
    ∃ at_ row, SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst start.sockets.tcp.host at_ row ∧
      row.generation ≠ 0#u64 ∧ NameSent (project m₀.tcpLog) (slotRecordId at_ row) := by
  obtain ⟨_, _, seen⟩ := point.seen
  have rel := point.reached.tcp
  unfold PublicTcpReached at rel
  rw [show tcpAtMtu state.sockets.tcp.host m.base.mtu = state.sockets.tcp.host by rw [← point.synced]] at rel
  obtain ⟨at_, row, -, slot, -, opened, sent⟩ := TcpTop.long_segment_sent rel ready long
  obtain ⟨old, held, same⟩ := point.rows.back at_ row slot
  rw [seen.follows.base, seen.follows.tcpLog, seen.follows.tcpEvents] at rel
  rw [seen.follows.tcpLog, same.id_eq] at sent
  exact ⟨at_, old, held, same.generation ▸ opened,
    TcpTop.TcpRel.sent_of_no_send reached.tcp rel (fun _ _ _ _ here => seen.quiet.noUserCall _ here trivial) sent⟩

end Point

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p}
  {g : Program} {r : Records}

/-- **Each refused length over 310 has a cause.** -/
theorem refused_cause (stands : StandsWith o s n before m g r) (link : IfaceLinkCalled before.ifaceState)
    (ledger : GotGaveOf g r) (udp : UdpUnused g r) (told : SentTold r.tcpLog r.tcpEvents)
    {call : PublicCall p before after} {step : Step} (ran : RunStepOf call step) :
    ∀ len ∈ step.refused, 310 < len →
      g.got.map Prod.snd ++ step.read ≠ [] ∨ g.udpRows ≠ [] ∨ g.leaving ≠ [] ∨ ∃ h, g.gave h ≠ [] := by
  intro len refused long
  cases refused_asked_for stands.reached link ran len refused with
  | short most => omega
  | ip point ready long =>
    have lower := point.reached.lower
    obtain ⟨_, got⟩ := point.reached.long_offer
      ((callTime_eq_val_of_le_max_instant lower.maxTime).2.2 ▸ lower.ready.ipClock) ready (by omega)
    obtain ⟨frame, old | new⟩ := packet_frame point got
    · exact .inl (List.append_ne_nil_of_left_ne_nil
        (List.ne_nil_of_mem (ledger.got frame (stands.records.linkEvents ▸ old))) _)
    · exact .inl (List.append_ne_nil_of_right_ne_nil _ (List.ne_nil_of_mem new))
  | udp point ready =>
    refine .inr (.inl fun none_ => datagram_sent point ready ?_)
    exact List.map_eq_nil_iff.mp (stands.records.udpLog.accepted_eq.symm.trans (udp none_).2.2)
  | tcp point ready long =>
    obtain ⟨at_, row, slot, opened, sent⟩ :=
      segment_sent point (stands.reached.recording []) ready (by omega)
    refine .inr (.inr ((stands.program.row_known stands.table slot opened).imp_right fun ⟨h, named⟩ => ⟨h, ?_⟩))
    rw [ledger.gave h _ named]
    exact told _ (stands.records.tcpLog ▸ sent)

#print axioms refused_cause

end StackAccept
