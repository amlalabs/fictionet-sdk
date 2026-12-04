import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Unsent.LinkMtuZero.HostLinkMtuZeroChooseLen

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

section Section1_LinkMtuZero

variable {M Bf Rn Rw Ow : Type}

theorem hostLinkMtuZero_prepare (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {hd : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (hz : HostLinkMtuZero s)
    (h : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (hd, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at h
  obtain ⟨⟨o, s1⟩, hcl, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hz1 := hostLinkMtuZero_choose_len mem hz hcl
  cases o with
  | none =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    subst hs; exact hz1
  | some len =>
    cases hprep : s1.prepared with
    | Nothing =>
      simp only [hprep] at h
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
      subst hs; exact hz1
    | Reset =>
      simp only [hprep] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
      subst hs; exact hz1
    | Row at_ =>
      simp only [hprep] at h
      obtain ⟨o1, _, h⟩ := bind_ok_inv h
      cases o1 with
      | none =>
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        subst hs; exact hz1
      | some row =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨b, ⟨tos, hop⟩⟩, htx, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        subst hs; exact hz1

end Section1_LinkMtuZero

#print axioms hostLinkMtuZero_prepare

end TcpLayerTopTimersRowUnsent
