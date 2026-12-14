import StackProofs.Lemmas.HeadlineBridges
import StackProofs.Lemmas.HeadlineResolution

/-! # The Link-IP join's lessons and Link's retry

Link tells IP nothing and IP learns nothing (`NoLesson`): IP's `learned`
answers `none` and leaves IP as it was, so the Link-IP join's lessons hold
for any relations (`JoinLessons.of_stutter`). Link's `want_retry` is its
`want` followed by its `wake`, so a `want` whose result has a wake has a
retry (`JoinCalls.want` for the Link-IP join). -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackHeadlineJoin

/-- Link's lesson instance: it is told nothing. -/
abbrev linkTold :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerToldNoLesson arrayLinkMem

/-- IP's lesson instance toward Link: it learns nothing. -/
abbrev ipLearns {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson mem

theorem ipLearns_stutter {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    (ipLearns mem).learned s = ok (none, s) := rfl

/-- **The Link-IP join's lessons**, for any relations of the two layers. -/
theorem link_ip_lessons {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 Q A Q' A' : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {I₁ : ArrayLink → List (Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8)) (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken fictionet_interface_frames.Device
      fictionet_interface_frames.Device Q A fictionet_interface_datagrams.SendRefusal) → Prop}
    {I₂ : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List (Ev
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.IpSend U32 Unit)
      (layer.PairRefusal
        (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8))))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken Q' A'
      fictionet_interface_datagrams.SendRefusal) → Prop}
    {backM backU okT} :
    JoinLessons linkTakes (ipTakes mem) linkTold (ipLearns mem) I₁ I₂ backM backU okT
      (fun _ => False) :=
  JoinLessons.of_stutter (ipLearns_stutter mem) (fun _ => rfl)

/-- Link's `want_retry` is its `want` then its `wake`: a `want` whose result
has a wake has a retry, with the same link. -/
theorem link_want_retry {l l' : ArrayLink} {now : U64}
    {q : fictionet_interface_packets.Frame U32} {w : U64}
    (want : linkTakes.LayerInst.want l now q = ok l')
    (wake : linkTakes.LayerInst.wake l' = ok w) :
    ∃ r, linkTakes.LayerInst.want_retry l now q = ok (r, l') := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
    arrayLinkMem l now q = ok l' at want
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
    arrayLinkMem l' = ok w at wake
  change ∃ r, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
    arrayLinkMem l now q = ok (r, l')
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
  rw [want, bind_ok, wake, bind_ok]
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end StackHeadlineJoin
