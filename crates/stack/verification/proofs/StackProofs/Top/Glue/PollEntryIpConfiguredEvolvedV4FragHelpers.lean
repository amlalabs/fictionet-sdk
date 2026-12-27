import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import IpLayer.Effect.V4.DeliverIcmp
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Echo
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostRules
import StackProofs.Top.Glue.RedirectLowGateway
import IpLayer.Top.Routed.StaticHop4
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedOwed
import IpLayer.Lemmas.V4.Deliver.Answer4OfErrorKind
import IpLayer.Lemmas.V4.Deliver.V4DeliverAnswers
import IpLayer.Lemmas.Reassemble.ReasmUnitMut
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Expire
import IpLayer.Lemmas.V4.Reasm.V4Reassembled
import StackProofs.Top.Glue.PollEntryIpConfiguredFragHelpersV4
import IpLayer.Lemmas.SpecFields.FragEvent4
import StackProofs.Top.Glue.PollReassemblyDrop

/-! IPv6 reassembly is untouched by an IPv4 fragment. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerFrontFitting
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedV4FragHelpers

variable {R MB : Usize}

/-- `ReasmV6Inv` is preserved when updating or adding a V4 key `(k, r_new)`. -/
theorem reasmV6Inv_append_v4 {cfg : HostConfig}
    {qr qr1 : List (Key × Reassembly)} {k : Key} {r_new : Reassembly}
    (hinv6 : ReasmV6Inv cfg qr) (hother : ∀ e ∈ qr1, e ∈ qr ∨ e = (k, r_new))
    (hv4 : ∃ sv dv pr i, k = .v4 sv dv pr i) :
    ReasmV6Inv cfg qr1 := by
  intro k0 r0 hm hk0
  rcases hother _ hm with h | hpair
  · exact hinv6 k0 r0 h hk0
  · obtain ⟨rfl, _⟩ := Prod.mk.inj hpair
    obtain ⟨_, _, _, _, hk4⟩ := hv4; obtain ⟨_, _, _, hk6⟩ := hk0
    rw [hk4] at hk6; cases hk6

end EvolvedV4FragHelpers

end StackGlue.Poll
