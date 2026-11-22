import FictionetLayerIp
import LayerRfc

/-! # IP asks the link for no padding

`pads_nothing`: every header IP answers for a transport's unit (`header`,
`Host::header_for`) asks the link below for a least length of zero, so the
frame is never padded for IP's sake (`Calls.PadsNothing`, the fact the
whole-stack joins take of each layer above the link). The link pads a frame
to its own minimum (Ethernet's 60 octets) by its own rule; IP's datagram
carries its length in its header (Total Length, Payload Length), so padding
after it is not IP's. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerPads

variable {B : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))

/-- The IP layer's `Takes` instance, over caller memory `B`. -/
local notation "ipTakes" =>
  Ip.Insts.Fictionet_coreLayerTakesAIpInputSharedASliceU8UpDatagramSharedASliceU8TransportErrorSharedASliceU8IcmpMessageTakenPairRefusalUpDatagramSharedASliceU8TransportErrorSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8IpSendTupleTupleFrameTupleOptionRefused iR iM

/-- Every header IP answers has least length zero. -/
theorem header_least (s : Ip B) (rq : fictionet_interface_datagrams.IpSend Unit Unit)
    (hd : fictionet_core.layer.Header (fictionet_interface_packets.Frame Unit))
    (h : (ipTakes).LayerInst.header s rq = ok (some hd)) : hd.least.val = 0 := by
  revert h
  simp only [Ip.Insts.Fictionet_coreLayerLayerIpSendTupleTupleFrameTuple.header, Host.header_for]
  split
  · split
    · rename_i d _
      intro h
      simp [lift] at h
      cases hr : s.host.route4 (core.num.U32.from_be_bytes d) with
      | ret hop =>
        rw [hr] at h
        cases hop with
        | none => simp at h
        | some n => simp at h; rw [← h]; rfl
      | vis e k => rw [hr] at h; simp [vis_not_ok] at h
      | div => rw [hr] at h; simp at h
    · simp
  · split
    · simp
    · rename_i d _
      intro h
      simp [lift] at h
      cases hr : s.host.hop6 rq.source (core.num.U128.from_be_bytes d) with
      | ret hop =>
        rw [hr] at h
        cases hop with
        | none => simp at h
        | some n => simp at h; rw [← h]; rfl
      | vis e k => rw [hr] at h; simp [vis_not_ok] at h
      | div => rw [hr] at h; simp at h

/-- IP pads nothing (`PadsNothing`), in every state. -/
theorem pads_nothing : Machines.Calls.PadsNothing (ipTakes) (fun _ => True) := by
  intro s rq hd _ h
  rw [header_least iR iM s rq hd h]
  exact Nat.zero_le _

#print axioms pads_nothing

end IpLayerPads
