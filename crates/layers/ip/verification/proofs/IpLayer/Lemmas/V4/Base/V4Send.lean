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
  kept : h' = { s.host with icmp := h'.icmp, ident4 := h'.ident4 }
  count : h'.icmp.count = s.host.icmp.count
  outcome :
    ((hop4For c e4 (redirOf s.host) from_ to_ 0#u8 = none ∨
        s.host.icmp.len.val = s.host.icmp.count.val) ∧
      IpLayerId4.IdsOwe c q.owed (IpLayerId4.hostIds s.host) [] (IpLayerId4.hostIds h') ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' } q) ∨
    ∃ nh f out, hop4For c e4 (redirOf s.host) from_ to_ 0#u8 = some nh ∧
      SentFrame4 c from_ to_ x data data nh f out ∧
      IpLayerId4.IdsOwe c q.owed (IpLayerId4.hostIds s.host) [f] (IpLayerId4.hostIds h') ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f))

/-- A frame `v4.send` queues for the next hop of a host without static routes may be owed. -/
theorem _root_.IpLayerTop.Part4.owed_ok {c : Config} {from_ to_ nh : U32} {most : Nat} {f : StackBoundary.Frame}
    (part : Part4 (wayBack4 from_ to_) (natBytes 4 nh.val) most f) (within : 20 + most ≤ c.mtu.val) {e4 : List Cidr4}
    {redir : Option (U32 × U32 × U8 × U32)} (hop : hop4For c e4 redir from_ to_ 0#u8 = some nh)
    (e6 : Addresses6) (g4 : List U32) (g6 : List U128) : OwedFrameOk c e4 e6 g4 g6 redir f := by
  have first := part.first
  have four : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := decide_eq_false (by omega)
  unfold OwedFrameOk
  refine ⟨part.length.trans within, part.tos,
    fun _ => ⟨part.read, by omega, clean4_of_first first, fun _ => ⟨first, part.more⟩⟩, fun st paths => ?_⟩
  simp only [four, Bool.false_eq_true, ↓reduceIte, part.goes, part.next_hop]
  have first_hop := firstHop4_of_hop4For c e4 e6 g4 g6 redir st paths from_ to_ 0#u8
  rw [hop] at first_hop
  exact first_hop

/-- The next hop a host without static routes finds. -/
theorem next_hop4_of_inv {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (from_ to_ : U32) :
    Host.next_hop4_for mem s.host from_ to_ 0#u8 =
      ok ((hop4For c e4 (redirOf s.host) from_ to_ 0#u8).map fun gateway => .V4 (core.num.U32.to_be_bytes gateway)) := by
  obtain ⟨addresses, read, bound, same⟩ := hinv.addr4
  obtain ⟨hop, next, hop_eq⟩ := ok_of_spec (next_hop4_for_spec mem s.host addresses read bound hinv.routes4Empty
    (by rw [hinv.cfgEq, same]; exact hinv.redirect_routed) from_ to_ 0#u8 ⟨false, hinv.none_taken4 _, fun no => Bool.noConfusion no⟩)
  rwa [hop_eq, hinv.cfgEq, same] at next

/-- `v4.send` keeps the invariant of a host without static routes. -/
theorem _root_.IpLayerTop.Sent4.ip_inv {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q : Whole.State} {h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owe : List StackBoundary.Frame} {from_ to_ : U32}
    {msg : fictionet_proto_ip.icmp.Message} {x : Icmp4Message} {whole data : Slice U8} {most : Nat}
    (sent : Sent4 mem c s.host q.owed from_ to_ msg x whole data most (hop4For c e4 (redirOf s.host) from_ to_ 0#u8) h' owe)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } := by
  rw [sent.kept]
  exact IpInvFrame.inv_frame hinv [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen, .ident4] [.owed]
    (by ip_frame_same [sent.count, sent.size]) (by ip_frame_same) (by
      ip_frame_rest
      case owed => exact sent.owes
      case ident4Key => exact sent.key.trans hinv.ident4Key
      case owedOk =>
        intro f member
        refine (List.mem_append.mp member).elim (hinv.owedOk f) fun member => ?_
        obtain ⟨_, hop, part⟩ := sent.part f member
        exact part.owed_ok sent.within hop e6 g4 g6)

/-- `v4.send` queues an ICMPv4 message that fits its path for the next hop, or nothing, and keeps the invariant. -/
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
    {most : U32} (path : Host.payload_max4 mem s.host to_ = ok most) (fits : 8 + data.length ≤ most.val)
    (within : 20 + most.val ≤ c.mtu.val) :
    ∃ h', V4SendPost mem c e4 e6 g4 g6 s q from_ to_ msg data x h' := by
  obtain ⟨mtu_ge, mtu_le⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  obtain ⟨h', owe, sent⟩ := v4_send_hop hinv.memLaws hinv.cfgEq (by omega) hinv.owed
    hinv.icmpCountHalf from_ to_ msg (.inl rfl) x hmsg_ok hquote_ok (by have := hinv.cfgOk.mtu_le; omega) path (by omega) within
    (next_hop4_of_inv hinv from_ to_)
  have inv := sent.ip_inv hinv
  have ids := sent.ids hinv.owed hinv.ident4Key hinv.nowBelowMax
  refine ⟨h', { run := sent.run, kept := sent.kept, count := sent.count, outcome := ?_ }⟩
  rcases sent.one fits (by have := hinv.icmpSizeMtu; omega) with ⟨rfl, why⟩ | ⟨nh, f, out, rfl, hop_, frame⟩
  · exact .inl ⟨why, ids, by simpa using inv⟩
  · exact .inr ⟨nh, f, out, hop_, frame, ids, inv⟩

end IpLayerV4
