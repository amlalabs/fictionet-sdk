import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefixSources
import StackProofs.Top.Glue.PollPublicPollJoinIpLog

/-! # Link and IP at the clock of the stack or behind it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip.Host IpLayerTop Machines Machines.Calls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {E : Type} {linkBase : lm.State} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws lm R MB pack.Rel₁}
variable {stack : stackOn! lm R MB} {target : U64}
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

#print axioms ColdWildcardLowerAt.staged
#print axioms ColdWildcardLowerAt.kept

end StackGlue.Poll
