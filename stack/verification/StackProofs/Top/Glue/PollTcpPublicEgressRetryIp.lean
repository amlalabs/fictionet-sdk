import StackProofs.Top.Glue.PollNativeUnifiedIpPrepared

/-! # IP's log across `want`

Asking IP to send later writes its wake times and nothing its history reads. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerPmtu IpLayerPathReport IpLayerV4 IpLayerV6 IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `want` keeps the routed log and the history as they are. -/
theorem IpNativeUnifiedRel.want_keeps {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32}
    {g6 : List U128} {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s next : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {now : U64}
    {rq : IpSend U32 Unit}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (wanted : (ipLayer R MB).want s now rq = ok next) :
    IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor next l h := by
  have asked := wanted
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want (ipMem R MB) s now rq = _ at asked
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at asked
  obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked
  obtain ⟨answer, header, _⟩ := Library.bind_ok_inv asked
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := live
  have headerSh : Host.header_for (ipMem R MB) (withShadowSix s e6).host rq = ok answer := by
    change Host.header_for (ipMem R MB) (withSixLimHost s.host _ _) rq = ok answer
    rw [host_header_for_sixLim]; exact header
  obtain ⟨shadow, wantedSh, frame⟩ :=
    ip_want_of_header (e4 := e4) (e6 := e6) (g4 := st.groups4) (g6 := st.groups6) (q := withShadowQSix st.q s.host.six e6)
      now rq atSt.inv.shadowRouted.cfgEq atSt.inv.shadowRouted.nowBelowMax
      atSt.inv.shadowRouted.ident4Clock atSt.inv.shadowRouted.ident4Deadline
      atSt.inv.shadowRouted.pmtu4 ⟨_, headerSh⟩
  obtain ⟨_, wanted', six, limit, same⟩ :=
    sixLim_transport_state (f := fun s0 => (StackDriven.Prepare.ipTakes R MB).LayerInst.want s0 now rq)
      (fun s0 x lim => ip_layer_want_sixLim (ipMem R MB) s0 now rq x lim) wantedSh
  cases Library.ok_inj (wanted'.symm.trans wanted)
  have inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 shadow (withShadowQSix st.q s.host.six e6) := by
    rcases frame with rfl | ⟨_, _, bound, updated⟩
    · exact atSt.inv.shadowRouted
    · rw [updated]
      exact { atSt.inv.shadowRouted with
        pmax := atSt.inv.shadowRouted.pmax.frame rfl rfl rfl
        routeCache := ⟨atSt.inv.shadowRouted.routeCache.last4_empty, atSt.inv.shadowRouted.routeCache.last6_valid⟩
        ident4Deadline := bound }
  have clock : next.host.now = s.host.now := ip_want_keeps_now wanted
  have redirect : redirOf next.host = redirOf s.host := by
    have read : redirOf (withShadowSix next e6).host = redirOf shadow.host :=
      congrArg (fun x => redirOf x.host) same
    rcases frame with rfl | ⟨_, _, _, updated⟩
    · exact read
    · rw [updated] at read; exact read
  exact ⟨c, e4, e6, r4, r6, st, { atSt with
    inv := atSt.inv.of_shadowStep (qSh' := withShadowQSix st.q s.host.six e6) six limit rfl (same.symm ▸ inv)
    noStale4 := by rw [redirect]; exact atSt.noStale4
    lt1280NoV6 := fun small => by rw [six]; exact atSt.lt1280NoV6 small
    now_eq := by rw [clock]; exact atSt.now_eq
    aged := by rw [clock]; exact atSt.aged }⟩

#print axioms IpNativeUnifiedRel.want_keeps

end StackGlue.Poll
