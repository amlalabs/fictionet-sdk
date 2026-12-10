import IpLayer.Top.Rfc.IpRelCore
import IpLayer.Inv.IpInv.FrameTactic

/-! # The relation ct does not read the deferral

`IpInv` and `IpRelAt` read no `deferred_at`: setting it (`deferred`,
`unblocked`) keeps them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem ipInv_with_deferred
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (d : U64) :
    IpInv mem c e4 e6 g4 g6 { s with deferred_at := d } q :=
  IpInvFrame.inv_frame hinv [.deferredAt] []
      (by ip_frame_same)
      (by ip_frame_same)
      (by ip_frame_rest)

theorem IpRelAt.with_deferred
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}
    (r : IpRelAt mem c e4 e6 g4 g6 ct zeroOk s l h q) (d : U64) :
    IpRelAt mem c e4 e6 g4 g6 ct zeroOk { s with deferred_at := d } l h q :=
  { r with inv := ipInv_with_deferred r.inv d }

theorem IpRelCore.with_deferred
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (r : IpRelCore mem c e4 e6 g4 g6 ct s l h) (d : U64) :
    IpRelCore mem c e4 e6 g4 g6 ct { s with deferred_at := d } l h :=
  let ⟨q, hq⟩ := r; ⟨q, hq.with_deferred d⟩

end IpLayerTop
