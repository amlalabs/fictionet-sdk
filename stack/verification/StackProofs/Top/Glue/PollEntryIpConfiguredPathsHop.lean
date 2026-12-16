import StackProofs.Top.Glue.PollEntryIpConfiguredState
import IpLayer.Lemmas.V4.Base.SpecDestChoice

/-! The IPv4 first hop of a path after a configuration. A Redirect can stand there with no
default router, so `ConfiguredPaths` takes the place of `PathsInv`, and the router the
Redirect names has to be a unicast one. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The router a Redirect in force names is no broadcast address of the host. -/
def RedirUnicast (e4 : List Cidr4) (redir : Option (U32 × U32 × U8 × U32)) : Prop :=
  ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → bcastHop4 e4 rg = false

theorem redirUnicast_of_host {R MB : Usize} {e4 : List Cidr4} {s : StackDriven.IpState R MB}
    (router : s.host.redirect4_set = true → bcastHop4 e4 s.host.redirect4_gw = false) :
    RedirUnicast e4 (redirOf s.host) := by
  intro rs rd rt rg redirect
  unfold redirOf at redirect
  split_ifs at redirect with enabled
  have gateway : s.host.redirect4_gw = rg :=
    congrArg (fun entry => entry.2.2.2) (Option.some.inj redirect)
  rw [← gateway]
  exact router enabled

/-- With a default router there is nothing a Redirect could lack. -/
theorem ConfiguredPaths.to_pathsInv {c : Config} {redirect : Option (U32 × U32 × U8 × U32)}
    {paths : HostPaths} (h : ConfiguredPaths c redirect paths) (router : c.gateway4 ≠ 0#u32) :
    PathsInv c redirect paths :=
  ⟨h.failed, h.learned, fun e he => ⟨h.entries6 e he, h.entries4 e he⟩,
    fun rs rd rt rg hr => ⟨router, h.inForce rs rd rt rg hr⟩⟩

/-- The first hops of an IPv4 path are the one native routing gives, with a default router
or without one. -/
theorem ConfiguredPaths.firstHop4_iff_hop4For {c : Config} {redir : Option (U32 × U32 × U8 × U32)}
    {st : HostPaths} (hp : ConfiguredPaths c redir st) {e4 : List Cidr4} (unicast : RedirUnicast e4 redir)
    (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (src dst : U32) (tos : U8) (hop : List UInt8) :
    FirstHop (hostOf c e4 e6 g4 g6) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
      ∃ y, hop4For c e4 redir src dst tos = some y ∧ hop = natBytes 4 y.val := by
  by_cases router : c.gateway4 = 0#u32
  swap
  · exact IpLayerV4.firstHop4_iff_hop4For c e4 e6 g4 g6 redir st (hp.to_pathsInv router) src dst tos hop
  have sameDirect : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
      direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
    simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
  have kept : ∀ x, ¬ Replaceable (hostOf c e4 e6 g4 g6) st false x := by
    intro x hr; unfold Replaceable at hr; rw [hp.failed] at hr; exact List.not_mem_nil hr.2.1
  constructor
  · intro first
    cases first with
    | onLink here =>
      rw [sameDirect] at here
      exact ⟨dst, by unfold hop4For; simp [here], rfl⟩
    | cached e remote found _ _ =>
      rw [sameDirect] at remote
      have key : e.key = ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ := by
        simpa [HostPaths.route, beq_iff_eq] using List.find?_some found
      rcases hp.entries4 e (List.mem_of_find?_eq_some found) (by rw [key]) with redirected | ⟨hasRouter, _⟩
      · obtain ⟨rs, rd, rt, rg, rfl, same, gateway⟩ := redirected
        rw [key] at same
        injection same with _ source destination service
        obtain rfl := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) source)
        obtain rfl := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) destination)
        obtain rfl := UScalar.eq_of_val_eq service
        refine ⟨rg, ?_, gateway⟩
        unfold hop4For
        rw [remote]
        simp [gatewayHop4, unicast _ _ _ _ rfl]
      · exact absurd router hasRouter
    | byDefault _ _ _ listed _ _ =>
      simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, router] at listed
  · rintro ⟨y, native, rfl⟩
    unfold hop4For at native
    cases near : direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
    | true =>
      simp only [near, ↓reduceIte, Option.some.injEq] at native
      subst native
      exact .onLink (by rw [sameDirect, near])
    | false =>
      simp only [near, Bool.false_eq_true, ↓reduceIte, router] at native
      cases redirect : redir with
      | none => simp [redirect] at native
      | some r =>
        obtain ⟨rs, rd, rt, rg⟩ := r
        simp only [redirect] at native
        split_ifs at native with path
        obtain ⟨rfl, rfl, rfl⟩ := path
        have legal := unicast _ _ _ _ redirect
        simp only [gatewayHop4, legal, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at native
        subst native
        exact .cached ⟨_, natBytes 4 rg.val⟩ (by rw [sameDirect, near]) (hp.inForce _ _ _ _ redirect) (kept _)
          (legal_of_not_bcastHop4 c e4 e6 g4 g6 _ rfl rg legal)

#print axioms ConfiguredPaths.to_pathsInv
#print axioms ConfiguredPaths.firstHop4_iff_hop4For

end StackGlue.Poll
