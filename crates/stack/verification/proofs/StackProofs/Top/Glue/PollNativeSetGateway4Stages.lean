import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Effect.Stack.DrainNotice
import FictionetLayerIp.Groups.Ip_set_gateway4
import StackProofs.Effect.Stack.FreshIp

/-! # `Ip.set_gateway4` as `Stack.configure` calls it

Read off the translated `Ip.set_gateway4`: the three native stages of the call, and
the host fields it leaves alone. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open StackDifftest (StackHost)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "IpMem" => IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661

variable {R MB : Usize}

/-- The host `Ip.set_gateway4` hands to `Host.keep_redirect4`: the new IPv4 default
gateway written, and the last IPv4 route looked up forgotten. -/
def gatewayWritten (h : StackHost R MB) (g : U32) : StackHost R MB :=
  { h with
      config := { h.config with gateway4 := g }
      last4 := (0#u32, none)
      last4_until := core.num.U64.MAX }

/-- The three native stages of one `Ip.set_gateway4` call and the hosts between them.
The Redirect put back is the one handed in, or with none the host's own. -/
structure SetGateway4Stages (ip : StackEffect.StackIp R MB) (now : U64) (g : U32)
    (learned : Option Redirect4) (out : StackEffect.StackIp R MB) where
  own : Option Redirect4
  taken : StackHost R MB
  kept : StackHost R MB
  take : Host.take_redirect4 (IpMem R MB) ip.host now = ok (own, taken)
  keep : Host.keep_redirect4 (IpMem R MB) (gatewayWritten taken g) now (learned.or own) = ok kept
  recheck : Host.revalidate_owed (IpMem R MB) kept now .V4 = ok out.host
  shape : out = { ip with host := out.host }

theorem set_gateway4_stages {ip out : StackEffect.StackIp R MB} {now : U64} {g : U32}
    {learned : Option Redirect4}
    (run : Ip.set_gateway4 (IpMem R MB) ip now g learned = ok out) :
    Nonempty (SetGateway4Stages ip now g learned out) := by
  unfold Ip.set_gateway4 at run
  obtain ⟨⟨own, taken⟩, take, run⟩ := Library.bind_ok_inv run
  obtain ⟨chosen, choose, run⟩ := Library.bind_ok_inv run
  obtain ⟨kept, keep, run⟩ := Library.bind_ok_inv run
  obtain ⟨checked, recheck, run⟩ := Library.bind_ok_inv run
  have outEq := (Library.ok_inj run).symm
  subst outEq
  have chosenEq : chosen = learned.or own := by
    cases learned <;> exact (Library.ok_inj choose).symm
  subst chosenEq
  exact ⟨{ own, taken, kept, take, keep, recheck, shape := rfl }⟩

/-- The host the IPv4 recheck starts from differs from the host handed in only in the
IPv4 default gateway, the last IPv4 route looked up and the Redirect fields. -/
theorem SetGateway4Stages.kept_frame {ip out : StackEffect.StackIp R MB} {now : U64} {g : U32}
    {learned : Option Redirect4} (gw : SetGateway4Stages ip now g learned out) :
    gw.kept = { ip.host with
      config := { ip.host.config with gateway4 := g }
      last4 := (0#u32, none)
      last4_until := core.num.U64.MAX
      redirect4_src := gw.kept.redirect4_src
      redirect4_dst := gw.kept.redirect4_dst
      redirect4_tos := gw.kept.redirect4_tos
      redirect4_set := gw.kept.redirect4_set
      redirect4_gw := gw.kept.redirect4_gw
      redirect4_router := gw.kept.redirect4_router } := by
  obtain ⟨own, taken, kept, take, keep, recheck, _⟩ := gw
  rcases take_redirect4_host_readback take with ⟨_, _, tookEq⟩ | ⟨_, tookEq, _⟩ <;>
    (subst tookEq
     rcases keep_redirect4_host_readback keep with keptEq | ⟨_, _, _, _, _, _, _, _, keptEq⟩ <;>
       (subst keptEq
        rfl))

/-- `Ip.set_gateway4` writes only the IPv4 default gateway, the last IPv4 route looked
up, the Redirect fields and the owed ring. -/
theorem SetGateway4Stages.host_frame {ip out : StackEffect.StackIp R MB} {now : U64} {g : U32}
    {learned : Option Redirect4} (gw : SetGateway4Stages ip now g learned out) :
    out.host = { ip.host with
      config := { ip.host.config with gateway4 := g }
      last4 := (0#u32, none)
      last4_until := core.num.U64.MAX
      redirect4_src := out.host.redirect4_src
      redirect4_dst := out.host.redirect4_dst
      redirect4_tos := out.host.redirect4_tos
      redirect4_set := out.host.redirect4_set
      redirect4_gw := out.host.redirect4_gw
      redirect4_router := out.host.redirect4_router
      icmp := out.host.icmp } := by
  obtain ⟨own, taken, kept, take, keep, recheck, _⟩ := gw
  rw [revalidate_owed_host_frame recheck]
  rcases take_redirect4_host_readback take with ⟨_, _, tookEq⟩ | ⟨_, tookEq, _⟩ <;>
    (subst tookEq
     rcases keep_redirect4_host_readback keep with keptEq | ⟨_, _, _, _, _, _, _, _, keptEq⟩ <;>
       (rw [keptEq]
        rfl))

/-- On a host with no Redirect, owing nothing, whose gateway is already `g` and whose last
IPv4 route is already forgotten, `Ip.set_gateway4` with no Redirect handed in returns the
layer as it is. -/
theorem set_gateway4_settled {ip : StackEffect.StackIp R MB} {now : U64} {g : U32}
    (unset : ip.host.redirect4_set = false) (empty : ip.host.icmp.len = 0#usize)
    (written : gatewayWritten ip.host g = ip.host) :
    Ip.set_gateway4 (IpMem R MB) ip now g none = ok ip := by
  have take := take_redirect4_unset ip now unset
  have check := revalidate_empty_owed ip now .V4 empty
  unfold Ip.set_gateway4
  refine Library.bind_eq_ok.mpr ⟨(none, ip.host), take, ?_⟩
  refine Library.bind_eq_ok.mpr ⟨none, rfl, ?_⟩
  refine Library.bind_eq_ok.mpr ⟨gatewayWritten ip.host g, rfl, ?_⟩
  refine Library.bind_eq_ok.mpr ⟨ip.host, by rw [written]; exact check, ?_⟩
  rfl

#print axioms set_gateway4_stages
#print axioms SetGateway4Stages.kept_frame
#print axioms SetGateway4Stages.host_frame
#print axioms set_gateway4_settled

end StackGlue.Poll
