import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import StackProofs.Effect.Tx.LinkIpChain
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.V6.Send.HostSameCore
import IpLayer.Top.LaterClock

/-! `IpEvolvedInv` across a later clock and fewer owed frames, and a configuration's IPv4 part with a static router. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedArrivalHelpers

variable {R MB : Usize}

end EvolvedArrivalHelpers

section EvolvedInvHelpers

variable {R MB : Usize}

/-- `hostOf` with static-selected `gateway4` equals `hostConfigWithStatic`. -/
theorem hostConfigWithStatic_v4_eq
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (sg4 : Option U32) (hnz : ∀ gw, sg4 = some gw → gw ≠ 0#u32) :
    hostOf { c with gateway4 := sg4.getD c.gateway4 } e4 e6 g4 g6 =
      hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none := by
  cases sg4 with
  | none => rfl
  | some gw =>
    have hne : gw ≠ 0#u32 := hnz gw rfl
    simp [hostOf, RfcFormIpReading.ipHostOf, hostConfigWithStatic, hne]

/-- Native `Host.set_now` on `IpEvolvedInv` at any call time: the clock becomes the later of
itself and the call's time, expired cache entries are dropped (preserving `IpConfiguredRouteCache`),
and all other fields are left untouched. `last6` stays fresh when the clock was not ahead of the call
or was fresh before. -/
theorem IpEvolvedInv.with_set_now_later
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ h',
      Host.set_now (StackEffect.Tx.ipMem R MB) s.host now = ok h' ∧
      h'.now.val = max (callNow now).val s.host.now.val ∧ h'.limit = s.host.limit ∧
      (s.host.now.val ≤ (callNow now).val ∨ Last6Fresh r6 s → Last6Fresh r6 { s with host := h' }) ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  have hct : fictionet_core.layer.call_time now = ok (callNow now) := call_time_eq now
  obtain ⟨moved, pick⟩ : ∃ moved : U64,
      (if callNow now > s.host.now then (ok (callNow now) : Result U64) else ok s.host.now) = ok moved := by
    split_ifs <;> exact ⟨_, rfl⟩
  have hmv : moved.val = max s.host.now.val (callNow now).val := IpLayerHost.later_clock_val pick
  have hle : s.host.now.val ≤ moved.val := by rw [hmv]; exact Nat.le_max_left _ _
  have hlt : moved.val < U64.max := by
    rw [hmv, callNow_val]; have := hinv.nowBelowMax; omega
  let p4 := if now >= s.host.last4_until then (0#u32, none) else s.host.last4
  let u4 := if now >= s.host.last4_until then core.num.U64.MAX else s.host.last4_until
  let p6 := if now >= s.host.last6_until then (0#u128, 0#u128, none) else s.host.last6
  let u6 := if now >= s.host.last6_until then core.num.U64.MAX else s.host.last6_until
  let h' : Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) :=
    { s.host with last4 := p4, last6 := p6, now := moved, last4_until := u4, last6_until := u6 }
  have hrun : Host.set_now (StackEffect.Tx.ipMem R MB) s.host now = ok h' := by
    unfold Host.set_now; rw [hct, bind_ok, pick, bind_ok]
    by_cases h4 : now >= s.host.last4_until <;> by_cases h6 : now >= s.host.last6_until <;>
      simp [h4, h6, h', p4, u4, p6, u6]
  have hinvNow := hinv.with_now hle hlt
  have hrc' : IpConfiguredRouteCache c e6 r4 r6 { s with host := h' } := by
    refine ⟨fun hr => ?_, fun src dst nh h6 => ?_⟩
    · dsimp only [h', p4]; split_ifs
      · rfl
      · exact hinv.routeCache.last4_empty hr
    · dsimp only [h', p6, u6] at h6 ⊢
      split_ifs at h6 with hexp
      · cases h6
      · obtain ⟨hsrc, t₀, ht₀, hhop, hlim⟩ := hinv.routeCache.last6_valid src dst nh h6
        exact ⟨hsrc, t₀, le_trans ht₀ hle, hhop, by simp only [hexp, ↓reduceIte]; exact hlim⟩
  have hfresh : s.host.now.val ≤ (callNow now).val ∨ Last6Fresh r6 s →
      Last6Fresh r6 { s with host := h' } := by
    intro hcase hr6 hne
    dsimp only [h', p6, u6] at hne ⊢
    by_cases hexp : now >= s.host.last6_until
    · simp only [hexp, ↓reduceIte] at hne; exact absurd rfl hne
    · simp only [hexp, ↓reduceIte] at hne ⊢
      have hlt_n : now.val < s.host.last6_until.val := by scalar_tac
      have hcn_le : (callNow now).val ≤ now.val := by rw [callNow_val]; omega
      rcases hcase with hcl | hold
      · rw [hmv]; omega
      · have := hold hr6 hne
        rw [hmv]; omega
  refine ⟨h', hrun, by rw [show h'.now = moved from rfl, hmv, Nat.max_comm], rfl, hfresh, { hinvNow with
    pmax := hinv.pmax.frame rfl rfl rfl
    last4 := fun d nh h => by
      dsimp only [h', p4] at h
      split_ifs at h with h4
      · cases h
      · exact hinv.last4 d nh h
    last4Redir := fun hr => by
      dsimp only [h', p4]
      split_ifs
      · rfl
      · exact hinv.last4Redir hr
    routeCache := hrc' }⟩

/-- `Host.set_now` at a call time not behind the clock: the clock becomes the call's time. -/
theorem IpEvolvedInv.with_set_now
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (hle : s.host.now.val ≤ (callNow now).val) :
    ∃ h',
      Host.set_now (StackEffect.Tx.ipMem R MB) s.host now = ok h' ∧
      h'.now = callNow now ∧ h'.limit = s.host.limit ∧
      Last6Fresh r6 { s with host := h' } ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  obtain ⟨h', hrun, hnow, hlim, hfresh, hinv'⟩ := hinv.with_set_now_later now
  exact ⟨h', hrun, UScalar.eq_of_val_eq (by rw [hnow]; omega), hlim, hfresh (Or.inl hle), hinv'⟩

theorem IpEvolvedInv.with_owed_sub
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {ic' : icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)}
    {fs' : List StackBoundary.Frame}
    (howes : Owes (StackEffect.Tx.ipMem R MB) ic' fs')
    (hcnt : ic'.count = s.host.icmp.count) (hsz : ic'.size = s.host.icmp.size)
    (hsub : ∀ f ∈ fs', f ∈ q.owed) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with icmp := ic' } } { q with owed := fs' } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl
    routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
    owed := howes
    icmpCountHalf := by rw [hcnt]; exact hinv.icmpCountHalf
    icmpSizeMtu := by rw [hsz]; exact hinv.icmpSizeMtu
    icmpSizeMax := by rw [hsz]; exact hinv.icmpSizeMax
    owedWire := fun f hf => hinv.owedWire f (hsub f hf)
    ringFrozen := by show q.ring = ic'.count.val; rw [hcnt]; exact hinv.ringFrozen }

end EvolvedInvHelpers

#print axioms hostConfigWithStatic_v4_eq
#print axioms IpEvolvedInv.with_set_now_later
#print axioms IpEvolvedInv.with_set_now
#print axioms IpEvolvedInv.with_owed_sub
end StackGlue.Poll
