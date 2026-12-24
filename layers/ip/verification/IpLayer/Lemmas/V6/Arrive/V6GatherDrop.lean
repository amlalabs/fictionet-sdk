import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Top.Fragment.FullTable

/-! IP's invariant reads the RFC reassembly table by its entries, not by their order. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem ipInv_reasm_reordered {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {entries : List (Key × Reassembly)}
    (inv : IpInv mem c e4 e6 g4 g6 s q) (same : ∀ e, e ∈ entries ↔ e ∈ q.reasm)
    (distinct : entries.Pairwise fun a b => a.1 ≠ b.1) :
    IpInv mem c e4 e6 g4 g6 s { q with reasm := entries } :=
  IpInvFrame.inv_frame inv [] [.reasm]
      (by ip_frame_same)
      (by ip_frame_same)
      (by
        ip_frame_rest
        case reasm => exact inv.reasm.reordered same distinct
        case reasmV4Ok => exact fun k r held => inv.reasmV4Ok k r ((same _).mp held)
        case sound => exact fun k r held => inv.sound k r ((same _).mp held)
        case v4Live => exact fun s d p i r held => inv.v4Live s d p i r ((same _).mp held))

end IpLayerV6
