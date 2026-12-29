import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Top.Glue.PollEntryIpConfigSpec
import StackProofs.Top.Glue.PollNativeConfigureOwed

/-! What `Host.keep_redirect4` answers when `Stack.configure` puts a Redirect back. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open IpLayerSix (installedSix)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- A native step that writes nothing the history tells of keeps `IpConfigRel` with the
same history: it needs the stable fields, the bounds, and the messages owed after it. -/
theorem IpConfigRel.keeps {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip ip' : StackDriven.IpState im} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : IpConfigRel hosts ctor ip g₂ h₂) (stable : IpConfigStable ip ip')
    (bounds : IpLiveBounds ip → IpLiveBounds ip')
    (owed : ∀ frames, Owes (StackEffect.Tx.ipMem im) ip.host.icmp frames →
      ∃ after, Owes (StackEffect.Tx.ipMem im) ip'.host.icmp after) :
    IpConfigRel hosts ctor ip' g₂ h₂ := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨after, owes⟩ := owed liveOwed body.live_owed
  refine ⟨q, after, ?_, body.kept⟩
  cases body.mode with
  | stable c e4 e6 g4 g6 atIp _ =>
    exact .staged c e4 e6 g4 g6 ip atIp stable (bounds body.bounds) owes
  | staged c e4 e6 g4 g6 baseIp baseAt before _ _ =>
    exact .staged c e4 e6 g4 g6 baseIp baseAt (before.trans stable) (bounds body.bounds) owes

/-- Putting a Redirect back answers, and writes only the Redirect's own fields. -/
theorem keep_redirect4_answers {floor : Nat} {ip : StackDriven.IpState im}
    (bounds : IpLiveBounds ip floor) (now : U64)
    (learned : Option Redirect4) :
    ∃ after, Host.keep_redirect4 (StackEffect.Tx.ipMem im) ip.host now learned = ok after ∧
      (after = ip.host ∨ ∃ r : Redirect4, after = { ip.host with
        redirect4_src := r.source, redirect4_dst := r.destination, redirect4_tos := r.tos,
        redirect4_set := true, redirect4_gw := r.gateway, redirect4_router := r.router }) := by
  cases learned with
  | none => exact ⟨ip.host, rfl, .inl rfl⟩
  | some r =>
    have read : (StackEffect.Tx.ipMem im).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref
      ip.host.v4 = ok ip.host.v4.to_slice := rfl
    have fits : ip.host.v4_len.val ≤ ip.host.v4.to_slice.length := by
      simpa [Array.to_slice, Slice.length] using bounds.v4Len
    obtain ⟨sends, hSends⟩ := IpLayerDropTo.sends_from4_answers (StackEffect.Tx.ipMem im) ip.host
      _ ip.host.routes4.to_slice read fits rfl r.source
    obtain ⟨near, hNear, _⟩ := Library.ok_of_spec (IpLayerV4.on_arrival_net_spec
      (StackEffect.Tx.ipMem im) ip.host.config _ ⟨[], []⟩ [] [] ip.host _ read fits rfl r.gateway)
    obtain ⟨wide, hWide, _⟩ := Library.ok_of_spec
      (broadcast_hop4_spec (StackEffect.Tx.ipMem im) ip.host _ read fits r.gateway)
    obtain ⟨ours, hOurs⟩ := IpLayerDropTo.sends_from4_answers (StackEffect.Tx.ipMem im) ip.host
      _ ip.host.routes4.to_slice read fits rfl r.gateway
    obtain ⟨_, _, _, route⟩ := route4_at_static (StackEffect.Tx.ipMem im) ip.host read fits
      (table := ip.host.routes4.to_slice) rfl r.destination now
    obtain ⟨routed, routes⟩ : ∃ routed, Host.routes4_by (StackEffect.Tx.ipMem im) ip.host r.router r.destination now =
      ok routed := ⟨_, routes4_by_run route r.router⟩
    obtain ⟨_, any, _⟩ := IpLayerRoutes.any_ip_ours4_rfc (StackEffect.Tx.ipMem im) ip.host
      ip.host.v4.to_slice ip.host.routes4.to_slice read rfl fits r.source
    obtain ⟨direct, hDirect, _⟩ := Library.ok_of_spec (is_direct4_taken_spec
      (StackEffect.Tx.ipMem im) ip.host ⟨[], []⟩ [] [] _ read fits r.source r.destination any)
    unfold Host.keep_redirect4
    simp only [hSends, hNear, hWide, hOurs, routes, hDirect, bind_ok]
    cases sends <;> cases near <;> cases wide <;> cases ours <;> cases routed <;> cases direct <;>
      first
        | exact ⟨_, rfl, .inl rfl⟩
        | exact ⟨_, rfl, .inr ⟨r, rfl⟩⟩

end StackGlue.Poll
