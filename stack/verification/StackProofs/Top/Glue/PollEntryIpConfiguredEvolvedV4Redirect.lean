import StackProofs.Top.Glue.PollEntryIpNativeV4Redirect
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostRules

/-! The configured IPv4 Redirect theorem follows from the native invariant
and the existing configured MTU bound. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV4Red (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section EvolvedV4Redirect

variable {R MB : Usize}

/-- Outcome of `v4.handle_redirect` on `IpEvolvedInv` with live `r4`/`r6`. -/
structure V4RedirectEvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (t : Nat) (w : List UInt8)
    (link : StackBoundary.LinkCast) (sender : U32) (msg : Slice U8)
    (h' : IpHostV4Red R MB) (act : Icmp4Action) (st' : HostPaths)
    (owed' : List StackBoundary.Frame) (sg4 : Option U32) : Prop where
  run : v4.handle_redirect (StackEffect.Tx.ipMem R MB) s.host sender msg = ok h'
  route_ok : ∀ gw, sg4 = some gw → ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some gw.bv)
  answer : Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices t q.paths w link act [] st'
  rerouted : Rerouted (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) st' q.owed owed'
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with paths := st', owed := owed' }
  no_stale : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) → r4 = [] ∨ NoStaleRoute4 (redirOf h') st'
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now

/-- Native `v4.handle_redirect` on `IpEvolvedInv` with live static routes
`r4`/`r6`. Completely unconditional when `r4 = []`; when `r4 ≠ []`, requires
`NoStaleRoute4`, a usable default gateway if a Redirect is installed, and
`q.owed = [] ∨ s.host.redirect4_set = false` (automatically satisfied in
`v4.deliver` where `q.owed = []`). -/
theorem v4_handle_redirect_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (hgw_cond : r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false))
    (hstage1 : r4 = [] ∨ q.owed = [] ∨ s.host.redirect4_set = false)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (sender : U32) (hsender : sender.val = v4Src w)
    (msg : Slice U8) (hmsg : wire msg.val = payload4 w)
    (h8 : 8 ≤ msg.length) (hcv : ChecksumVerifies (payload4 w))
    (ht5 : byteAt (payload4 w) 0 = 5) (t : Nat) :
    ∃ h' act st' owed' sg4, V4RedirectEvolvedPost c e4 e6 r4 r6 g4 g6 s q t w link sender msg h' act st' owed' sg4 := by
  obtain ⟨h', action, paths, owed, gateway, post⟩ :=
    native_v4_handle_redirect hinv.toNative hns hgw_cond hstage1 w hw hwh hclean hp1 link haddr
      d_m hdm hdm_pay sender hsender msg hmsg h8 hcv ht5 t
  have mtu : 576 ≤ c.mtu.val ∨ e6 ≠ [] := by
    by_cases noV6 : e6 = []
    · exact Or.inl (by simpa only [noV6, ↓reduceIte] using hinv.cfgOk.mtu_ge)
    · exact Or.inr noV6
  exact ⟨h', action, paths, owed, gateway,
    ⟨post.run, post.route_ok, post.answer, post.rerouted, post.inv.toEvolved mtu,
      post.no_stale, post.limit_last, post.now_kept⟩⟩

end EvolvedV4Redirect

#print axioms v4_handle_redirect_evolved

end StackGlue.Poll
