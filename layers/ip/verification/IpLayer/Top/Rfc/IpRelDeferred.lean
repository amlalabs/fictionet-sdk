import IpLayer.Top.Rfc.IpRelCore
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Effect.Ip.Unblocked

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
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}
    (r : IpRelAt mem H c e4 e6 g4 g6 ct zeroOk s l h q) (d : U64) :
    IpRelAt mem H c e4 e6 g4 g6 ct zeroOk { s with deferred_at := d } l h q :=
  { r with inv := ipInv_with_deferred r.inv d }

theorem IpRelCore.with_deferred
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (r : IpRelCore mem H c e4 e6 g4 g6 ct s l h) (d : U64) :
    IpRelCore mem H c e4 e6 g4 g6 ct { s with deferred_at := d } l h :=
  let ⟨q, hq⟩ := r; ⟨q, hq.with_deferred d⟩

theorem ipInv_with_retry
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (d : U64) (retry : Option (fictionet_core.addresses.Address × fictionet_core.layer.Retry)) :
    IpInv mem c e4 e6 g4 g6 { s with deferred_at := d, retry := retry } q :=
  IpInvFrame.inv_frame hinv [.deferredAt] []
      (by ip_frame_same)
      (by ip_frame_same)
      (by ip_frame_rest)

theorem IpRelAt.with_retry
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {q : Whole.State}
    (r : IpRelAt mem H c e4 e6 g4 g6 ct zeroOk s l h q) (d : U64) (retry : Option (fictionet_core.addresses.Address × fictionet_core.layer.Retry)) :
    IpRelAt mem H c e4 e6 g4 g6 ct zeroOk { s with deferred_at := d, retry := retry } l h q :=
  { r with inv := ipInv_with_retry r.inv d retry }

theorem IpRelCore.with_retry
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (r : IpRelCore mem H c e4 e6 g4 g6 ct s l h) (d : U64) (retry : Option (fictionet_core.addresses.Address × fictionet_core.layer.Retry)) :
    IpRelCore mem H c e4 e6 g4 g6 ct { s with deferred_at := d, retry := retry } l h :=
  let ⟨q, hq⟩ := r; ⟨q, hq.with_retry d retry⟩

theorem IpRelHosts.with_retry
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv}
    (r : IpRelHosts mem H c₀ e4 g4 g6 ct s l h) (d : U64) (retry : Option (fictionet_core.addresses.Address × fictionet_core.layer.Retry)) :
    IpRelHosts mem H c₀ e4 g4 g6 ct { s with deferred_at := d, retry := retry } l h :=
  let ⟨c, e6, hc, hr⟩ := r; ⟨c, e6, hc, hr.with_retry d retry⟩

/-- `lower_progress` keeps the host and the invariant. -/
theorem ipInv_lower_progress
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∃ s', Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress mem s = ok s' ∧
      s'.host = s.host ∧ IpInv mem c e4 e6 g4 g6 s' q := by
  rcases IpEffect.ip_lower_progress_effect mem s with kept | cleared
  · exact ⟨s, kept, rfl, hinv⟩
  · exact ⟨_, cleared, rfl, ipInv_with_retry hinv _ _⟩

end IpLayerTop

