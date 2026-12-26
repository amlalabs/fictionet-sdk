import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.Send.OwedFrame
import IpLayer.Lemmas.V4.Base.Taken
import IpLayer.Top.Error4.Key
import IpLayer.Top.Error4.Send

/-! # IP layer proofs: V4 Base

`v4_send_spec`: what `v4::send` leaves on a host without static routes, read off `v4_send_hop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- What `v4.send` of the ICMPv4 message `msg` (read as `x`) with body `data` from `from_` to `to_` leaves on a host
without static routes: the host `h'` with either nothing queued or the frame `f` for the next hop `nh`. -/
structure V4SendPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (x : Icmp4Message) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : v4.send mem s.host (from_, to_) msg data = ok h'
  kept : h' = { s.host with icmp := h'.icmp }
  count : h'.icmp.count = s.host.icmp.count
  outcome :
    ((c.mtu.val < 28 + data.length ∨
        hop4For c e4 (redirOf s.host) from_ to_ 0#u8 = none ∨
        s.host.icmp.len.val = s.host.icmp.count.val) ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' } q) ∨
    ∃ nh f out, hop4For c e4 (redirOf s.host) from_ to_ 0#u8 = some nh ∧
      SentFrame4 c from_ to_ x data data nh f out ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f))

/-- A frame `v4.send` queues for the next hop of a host without static routes may be owed. -/
theorem _root_.IpLayerTop.SentFrame4.owed_ok {c : Config} {from_ to_ nh : U32} {meaning : Icmp4Message} {whole data : Slice U8}
    {f : StackBoundary.Frame} {out : Ipv4Datagram} (sent : SentFrame4 c from_ to_ meaning whole data nh f out)
    {e4 : List Cidr4} {redir : Option (U32 × U32 × U8 × U32)} (hop : hop4For c e4 redir from_ to_ 0#u8 = some nh)
    (e6 : Addresses6) (g4 : List U32) (g6 : List U128) : OwedFrameOk c e4 e6 g4 g6 redir f := by
  have key : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, 0⟩ := by
    rw [key4_of_carriesCut sent.carries]
    unfold key4Datagram
    rw [sent.src_eq, sent.dst_eq, sent.tos_zero]; rfl
  obtain ⟨_, carried, carries, same⟩ := sent.carries
  have header : carried.header.ihl.toNat = 5 ∧ carried.header.df = true ∧ carried.header.mf = false ∧
      carried.header.fragmentOffset.toNat = 0 := by
    rcases same with rfl | ⟨_, _, _, header⟩
    · exact ⟨sent.ihl_eq, sent.dont_fragment, sent.unfragmented.2, sent.unfragmented.1⟩
    · rw [header]; exact ⟨sent.ihl_eq, sent.dont_fragment, sent.unfragmented.2, sent.unfragmented.1⟩
  have version := sent.version
  have first := first_octet carries.1.fields.meaning version header.1
  have four : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := decide_eq_false (by omega)
  unfold OwedFrameOk
  refine ⟨sent.fits, sent.tos, fun _ => ⟨⟨carried, ?_, header.2⟩, version, clean4_of_first first, sent.header4⟩, fun st paths => ?_⟩
  · rw [← ipv4Meaning_sending_eq_recv_no_opts _ (by unfold v4HeaderLen v4Ihl; omega)]
    exact carries.1.fields.meaning
  · simp only [four, Bool.false_eq_true, ↓reduceIte, key, sent.next_hop]
    have first_hop := firstHop4_of_hop4For c e4 e6 g4 g6 redir st paths from_ to_ 0#u8
    rw [hop] at first_hop
    exact first_hop

/-- `v4.send` queues one ICMPv4 message for the next hop, or nothing, and keeps the invariant. -/
theorem v4_send_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (x : Icmp4Message)
    (hmsg_ok : match msg with
      | .V4EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire data.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          x = .destinationUnreachable code.bv none (wire data.val)
      | .V4TimeExceeded code => code.val = 1 ∧ x = .timeExceeded code.bv (wire data.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ =>
          (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
          v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max) :
    ∃ h', V4SendPost mem c e4 e6 g4 g6 s q from_ to_ msg data x h' := by
  obtain ⟨addresses, read, bound, same⟩ := hinv.addr4
  obtain ⟨mtu_ge, mtu_le⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨hop, next, hop_eq⟩ := ok_of_spec (next_hop4_for_spec mem s.host addresses read bound hinv.routes4Empty from_ to_
    0#u8 ⟨false, hinv.none_taken4 _, fun no => Bool.noConfusion no⟩)
  rw [hop_eq, hinv.cfgEq, same] at next
  obtain ⟨h', owe, sent⟩ := v4_send_hop hinv.memLaws hinv.cfgEq (by omega) mtu_le hinv.owed hinv.icmpSizeMtu
    hinv.icmpCountHalf from_ to_ msg (.inl rfl) x hmsg_ok hquote_ok hfit_u32 next
  have owing (frame : Option StackBoundary.Frame) (is : owe = frame.toList)
      (ready : ∀ f ∈ owe, OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f) :
      IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths frame) := by
    rw [sent.kept]
    exact IpInvFrame.inv_frame hinv [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen] [.owed]
      (by ip_frame_same [sent.count, sent.size]) (by ip_frame_same) (by
        ip_frame_rest
        case owed => rw [State.owe, ← is]; exact sent.owes
        case owedOk =>
          intro f member
          rw [State.owe, ← is] at member
          exact (List.mem_append.mp member).elim (hinv.owedOk f) (ready f))
  refine ⟨h', { run := sent.run, kept := sent.kept, count := sent.count, outcome := ?_ }⟩
  rcases sent.outcome with ⟨none_, why⟩ | ⟨nh, f, out, one, hop_, frame⟩
  · exact .inl ⟨why, by simpa [State.owe] using owing none none_ (by simp [none_])⟩
  · refine .inr ⟨nh, f, out, hop_, frame, ?_⟩
    exact owing (some f) one fun g member => by
      obtain rfl := List.mem_singleton.mp (one ▸ member)
      exact frame.owed_ok hop_ e6 g4 g6

end IpLayerV4
