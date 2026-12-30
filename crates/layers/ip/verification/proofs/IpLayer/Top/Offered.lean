import IpLayer.Lemmas.DeferralKept
import IpLayer.Lemmas.Queue.Front

/-! # The packet that `prepare` offers -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_packets fictionet_layer_ip IpLayerWire IpLayerQueue

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {head : layer.Header (Frame U32)} {now : U64}

/-- An offered header is that of the message at the head of the queue. -/
theorem ip_prepare_some_front (laws : MemLaws mem)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem ip now = ok (some head, after)) :
    icmp.Icmp.front mem after.host.icmp = ok (some head) :=
  (IpLayerMoves.prepare_deferral laws ran).2 head rfl

/-- `prepare` offered `head`, and left the host as it is. -/
def Offered (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (head : layer.Header (Frame U32)) : Prop :=
  ∃ before after now, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem before now =
    ok (some head, after) ∧ after.host = host

theorem Offered.of_prepare
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem ip now = ok (some head, after)) :
    Offered mem after.host head := ⟨_, _, _, ran, rfl⟩

/-- `head` asks the layer below to take the frame `f`. -/
structure HeaderOf (head : layer.Header (Frame U32)) (f : StackBoundary.Frame) : Prop where
  len : head.len.val = f.bytes.length
  bytes : head.requested.bytes.val = f.bytes.length
  hop : addrOf head.requested.next_hop = f.nextHop
  tos : head.requested.tos.val = f.tos

/-- The first message owed is offered. -/
theorem Offered.message (laws : MemLaws mem) (offered : Offered mem host head) {owed : List StackBoundary.Frame}
    (owes : Owes mem host.icmp owed) : ∃ f rest, owed = f :: rest ∧ HeaderOf head f := by
  obtain ⟨_, _, _, ran, rfl⟩ := offered
  obtain ⟨_, read, empty, some_⟩ := front_spec mem _ _ owes
  cases Library.ok_inj (read.symm.trans (ip_prepare_some_front laws ran))
  cases owed with
  | nil => cases empty rfl
  | cons f rest =>
    obtain ⟨_, same, len, hop, bytes, tos, -⟩ := some_ f rest rfl
    cases same
    exact ⟨f, rest, rfl, len, bytes, hop, tos⟩

end IpLayerTop
