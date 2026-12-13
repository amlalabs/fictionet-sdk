import FictionetLayerLink
import Library

/-! # `Link::pull` (the `Takes` impl): what it hands up

`pull` answers `Nothing` while nothing is owed up and no timer is due, and
otherwise runs `Link::pull_owed`, which runs the due timers and then hands
up the head of the owed-up ring. If a pop makes room, the link can queue
the current router report. The returned notice is an address report,
link parameters or an unreachable next hop (`OwedUp`), never a packet. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- A record the link hands IP that is not a packet: an address report,
link parameters, or an unreachable next hop. -/
def UpNotice : fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Packet _ => False
  | _ => True

/-- `pull_owed` hands up only notices. -/
theorem pull_owed_up_notice (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {x : fictionet_interface_packets.ToIp (Slice U8)} {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.pull_owed mem s now = ok (.Up x, s')) : UpNotice x := by
  unfold Link.pull_owed at h
  obtain ⟨s1, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨s2, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨s3, -, h⟩ := Library.bind_ok_inv h
  split at h
  · cases (Library.ok_pair_inj h).1
  · obtain ⟨sl, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨item, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨i, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨i1, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨i2, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨s4, -, h⟩ := Library.bind_ok_inv h
    split at h
    · cases (Library.ok_pair_inj h).1
      trivial
    · cases (Library.ok_pair_inj h).1
      trivial
    · obtain ⟨a, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨s4, -, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).1
      trivial
    · obtain ⟨a, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨s4, -, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).1
      trivial

/-- **`pull` hands up only notices.** -/
theorem pull_up_notice (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {x : fictionet_interface_packets.ToIp (Slice U8)} {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      mem s now = ok (.Up x, s')) : UpNotice x := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at h
  split at h
  · cases (Library.ok_pair_inj h).1
  · exact pull_owed_up_notice mem s now h

end LinkEffect
