import IpLayer.Top.SendKeepsRouting
import IpLayer.Lemmas.Send.Wrap4NoRoutes
import DatagramsInterface.Effect.LeadingNone
import LayerIpAcceptance.SendFixture
import Ipv4Write

/-! A started host that holds a Redirect, with nothing owed, sends to another path, seen through
`wrap_keeps_routing`: the Redirect stays. A host without it does not keep the routing. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerAcceptance

set_option autoImplicit false

namespace IpLayerTop.SendKeepsRoutingWitness

theorem redirect_stays : ∃ ip next out',
    ip.host.redirect4_set = true ∧ ip.host.last4.1 ≠ core.num.U32.from_be_bytes fixtureDestination ∧
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap testMem ip 0#u64
      { testRq with df_mode := .Do } zeroBuf = ok (next, out') ∧
    KeepsRouting ip.host next.host ∧
    ¬ KeepsRouting ip.host { next.host with redirect4_set := false } := by
  obtain ⟨started, start⟩ := ip_starts_net_default
  obtain ⟨_, _, built⟩ := IpLayerBuild.ip_build_spec testMem testMem_laws hostCfg hostLimits hostArenas
    hostAddrs4 hostAddrs6 emptyG4 emptyG6 started start
  have inv := built.inv
  obtain ⟨entries, view, _⟩ := inv.pmtu4
  let ip := { started with host := { started.host with redirect4_set := true, last4 := (0#u32, none) } }
  obtain ⟨⟨wrote, out'⟩, write, form⟩ := Library.ok_of_spec (Ipv4Write.ipv4_header_write zeroBuf
    { tos := 0#u8, identification := 0#u16, dont_fragment := true, ttl := ip.host.config.hop_limit,
      protocol := 17#u8, source := core.num.U32.from_be_bytes fixtureSource,
      destination := core.num.U32.from_be_bytes fixtureDestination })
  have written : wrote = true := by
    cases wrote
    · exact absurd (by decide) form.2
    · rfl
  subst written
  obtain ⟨_, _, run, _⟩ := IpLayerSend.wrap4_writes (ip := ip) (rq := { testRq with df_mode := .Do })
    (id := 0#u16) (after := ip.host.ident4) testMem_laws inv.addr4 view rfl rfl rfl
    (fun one => Bool.noConfusion one.noRedirect) (And.intro rfl rfl)
    ⟨_, write, ite_eq_left DatagramsEffect.none_len⟩
  refine ⟨ip, _, out', rfl, ?_, run, wrap_keeps_routing run, fun same => Bool.noConfusion same.redirect4_set⟩
  intro none
  have value : (0#u32 : U32).val = _ := congrArg UScalar.val none
  rw [IpLayerWire.u32_from_be_bytes_val] at value
  revert value
  decide

end IpLayerTop.SendKeepsRoutingWitness
