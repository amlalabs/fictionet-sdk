import RfcFormLinkCalls.Memory
import LinkWork.HeaderWork
import FictionetLayerLinkCounted.Link_mtu_for
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_wrap
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_want

/-! # Work of the bare-medium public send views -/

open Aeneas Aeneas.Std Result Counted LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

variable {lm : _root_.Link.Calls.LinkMemory}

theorem Link.decide_bare_work (self : lm.State) (request : fictionet_interface_packets.Frame U32)
    (bare : self.medium = Medium.Ip) :
    Bounded (Link.decide lm.mem self request)
      (1 + (Link.supports_family.cost + (Link.fits_mtu.cost + Link.mtu_for.cost))) := by
  unfold Link.decide
  rw [bare]
  simp only [Counted.c_pure_bind_value, ↓reduceIte]
  apply (Bounded.bind_tick (K := Link.supports_family.cost + (Link.fits_mtu.cost + Link.mtu_for.cost)))
  apply Bounded.bind (K₂ := Link.fits_mtu.cost + Link.mtu_for.cost) (Link.supports_family.bounded lm.mem self request.next_hop)
  intro b
  cases b with
  | false => exact Bounded.pure_le _ _
  | true =>
    simp only [↓reduceIte]
    apply Bounded.bind (K₂ := Link.mtu_for.cost) (Link.fits_mtu.bounded lm.mem self request)
    intro b
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Nat.add_zero Link.mtu_for.cost]
      exact Bounded.bind (K₂ := 0) (Link.mtu_for.bounded lm.mem self request.next_hop)
        (fun _ => Bounded.pure _)
    | true => exact Bounded.pure_le _ _

theorem Link.header_bare_work (self : lm.State) (request : fictionet_interface_packets.Frame U32)
    (bare : self.medium = Medium.Ip) :
    Bounded (Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem self request)
      (1 + (1 + ((1 + (Link.supports_family.cost + (Link.fits_mtu.cost + Link.mtu_for.cost))) + 2))) :=
  Link.header_work self request (Link.decide_bare_work self request bare)

theorem Link.wrap_bare_work (self : lm.State) (now : U64)
    (request : fictionet_interface_packets.Frame U32) (out : Slice U8)
    (bare : self.medium = Medium.Ip) :
    Bounded (Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap lm.mem self now request out) 1 := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
  rw [bare]
  simp only [Counted.c_pure_bind_value, ↓reduceIte]
  apply (Bounded.bind_tick (K := 0))
  exact Bounded.pure _

theorem Link.want_bare_work (self : lm.State) (now : U64)
    (request : fictionet_interface_packets.Frame U32) (bare : self.medium = Medium.Ip) :
    Bounded (Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want lm.mem self now request) 1 := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
  rw [bare]
  simp only [Counted.c_pure_bind_value, ↓reduceIte]
  apply (Bounded.bind_tick (K := 0))
  exact Bounded.pure _

end fictionet_layer_link.Counted
