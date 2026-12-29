import LayerRfc
import FictionetInterfaceDatagrams
import FictionetInterfaceFrames
import FictionetInterfacePackets

/-! # What crossed between the link and the layers beside it -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace LinkLayerForm

/-- Link-to-IP boundary event history type matching `LinkLayerTop.TopRel`. -/
abbrev LinkCrossed :=
  List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
    (fictionet_interface_packets.ToIp (Slice U8))
    (fictionet_interface_packets.Frame U32)
    fictionet_interface_packets.Taken
    fictionet_interface_frames.Device
    fictionet_interface_frames.Device
    fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer
    fictionet_interface_datagrams.SendRefusal)

end LinkLayerForm
