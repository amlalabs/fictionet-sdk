import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefixSources
import StackProofs.Top.Glue.PollPublicPollJoinIpLog

/-! # Link and IP over one accepted configuration

Link goes on by the configuration events of its log and IP by the commit, each from the
log it had. Nothing passes between them, above IP or below Link. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip.Host IpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
variable {stack : Stack R MB} {target : U64}
variable {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}

/-- Link and IP at the clock of the stack are staged at Link's own clock. -/
theorem ColdWildcardLowerAt.staged
    (live : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor stack target ll lh il ih)
    (ready : LowerStackReady stack) (maxTime : stack.last_now ≤ facade.MAX_INSTANT_MS) :
    ∃ target, ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor stack target ll lh il ih := by
  rcases live with staged | aligned
  · exact ⟨target, staged⟩
  · refine ⟨stack.link.now, laws.of_rel aligned.link, ?_, aligned.ip, aligned.clock⟩
    rw [(callNow_eq_of_le_max_instant_ms maxTime).2]
    exact ready.linkClock

/-- Each layer's history is one its RFC allows, whether Link is at the clock of the stack
or behind it. -/
theorem ColdWildcardLowerAt.kept
    (live : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor stack target ll lh il ih) :
    Kept pack.r₁ _root_.Link.Calls.linkReading ll lh ∧
      Kept (ipNativeRoutedRfc ipCfg e4 g4 g6 six) RfcFormIpReading.ipReading il ih := by
  rcases live with staged | aligned
  · exact ⟨pack.m₁.kept (laws.at_target staged.link), staged.ip.kept⟩
  · exact ⟨pack.m₁.kept aligned.link, aligned.ip.kept⟩

/-- An accepted `Stack.configure` adds to the two logs and to no history. IP sends no message. -/
theorem ColdWildcardLowerAt.configured
    (live : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor stack target ll lh il ih)
    (ready : LowerStackReady stack) (maxTime : stack.last_now ≤ facade.MAX_INSTANT_MS)
    {out : Stack R MB} {addrs4 : Array fictionet_layer_ip.Cidr4 8#usize} {len4 : Usize}
    {addrs6 : Array fictionet_layer_ip.Cidr6 8#usize} {len6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (ran : Stack.configure stack addrs4 len4 addrs6 len6 routing = ok (true, out)) :
    ∃ target le ie, ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor out target
      (ll ++ le) lh (il ++ ie) ih ∧ ipOwedOutputs ie = [] := by
  obtain ⟨target, staged⟩ := live.staged ready maxTime
  obtain ⟨_, _, ipKept, _, clock⟩ := stack_configure_factor ran
  have call := (callNow_eq_of_le_max_instant_ms maxTime).2
  have targetLe : target.val ≤ stack.last_now.val := by
    have le := staged.targetTime
    rwa [call] at le
  obtain ⟨next, le, time, stage⟩ := laws.configure_batch staged.link targetLe ready.linkClock ran
  obtain ⟨_, _, _, _, _, _, at_⟩ := staged.ip
  have ip := (at_.commit_step ran).1
  refine ⟨next, le, _, .inl ⟨stage, ?_, ⟨_, _, _, _, _, _, ip⟩, ?_⟩, rfl⟩
  · rw [clock, call, ← clock]; exact time
  · rw [ipKept.2.2.2.2.1, clock]; exact staged.clock

#print axioms ColdWildcardLowerAt.staged
#print axioms ColdWildcardLowerAt.kept
#print axioms ColdWildcardLowerAt.configured

end StackGlue.Poll
