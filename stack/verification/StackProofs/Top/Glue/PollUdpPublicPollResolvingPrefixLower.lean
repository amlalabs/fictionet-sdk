import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull
import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicAcquisition
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness
import StackProofs.Top.Glue.PollNativeOwedOutputPrefix

/-! # Link and IP over the clock advance, the configure and the acquisition switch -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip.Host IpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}

/-- What the stack is after `routes_due` took `timed` to `cfg`: Link and IP went on
from the histories they had, no frame crossed the device, and the cached sources,
the clocks and the medium hold. Nothing is said of the sockets or their lookups,
which the call does not take. -/
structure ColdWildcardConfigured (pack : LinkBundlePack linkBase mtu E)
    (laws : LinkStagedClockLaws R MB pack.Rel₁) (ipCfg : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128) (six : Whole.Six)
    (ctor : Whole.State → Prop) (timed cfg : iface.InterfaceOf R MB)
    (ll : List E) (lh : List PollLinkEv) (il : List IpNativeRoutedEv) (ih : List IpEv) : Prop where
  lower : ∃ target le lhe ie ihe, ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor cfg.stack target
    (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧ linkDeviceFrames lhe = [] ∧ IpEvDeltaNoUnit ihe
  sources : StackUdpSourcesValid cfg.stack
  ready : LowerStackReady cfg.stack
  medium : cfg.stack.link.medium = timed.stack.link.medium

/-- The clock a layer is called with grows with the stack's. -/
private theorem callNow_mono {a b : U64} (le : a.val ≤ b.val) :
    (Machines.callNow a).val ≤ (Machines.callNow b).val := by
  have top : U64.max = 18446744073709551615 := by rw [U64.max_eq]
  unfold Machines.callNow
  split <;> split <;> simp_all <;> omega

private theorem callTime_mono {a b : U64} (le : a.val ≤ b.val) : callTime a ≤ callTime b := by
  unfold callTime; omega

/-- The poll's clock advance leaves both lower histories as they are. -/
theorem ColdWildcardLowerAt.advance_time {before timed : iface.InterfaceOf R MB} {timestamp eff : time.Instant}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor before.stack target ll lh il ih)
    (ready : LowerStackReady before.stack)
    (advance : iface.InterfaceOf.advance_time before timestamp = ok (eff, timed)) :
    ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor timed.stack target ll lh il ih := by
  have stack := iface_advance_time_stack advance
  have mono := (advance_time_keeps_ready advance ready).2.1
  rcases live with staged | aligned
  · refine .inl ⟨?_, staged.targetTime.trans (callNow_mono mono), ?_, ?_⟩
    · rw [stack]; exact staged.link
    · rw [stack]; exact staged.ip
    · rw [show timed.stack.ip = before.stack.ip by rw [stack]]
      exact staged.clock.trans (callTime_mono mono)
  · refine .inr ⟨?_, ?_, ?_⟩
    · rw [stack]; exact aligned.link
    · rw [stack]; exact aligned.ip
    · rw [show timed.stack.ip = before.stack.ip by rw [stack]]
      exact aligned.clock.trans (callTime_mono mono)

/-- The switch that lets IP take an IPv4 address changes IP only. -/
theorem ColdWildcardLowerAt.acquiring {before after : Stack R MB} {active : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor before target ll lh il ih)
    (valid : StackUdpSourcesValid before)
    (run : Stack.set_acquiring4 before active = ok after) :
    StackUdpSourcesValid after ∧ ∃ ie ihe, ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor after target
      ll lh (il ++ ie) (ih ++ ihe) ∧ IpEvDeltaNoUnit ihe := by
  rcases live with staged | aligned
  · obtain ⟨ip, native, _, reached⟩ :=
      staged.ip.set_acquiring4_step (match before.link.medium with | .Ethernet => active | .Ip => false)
    have written : after = { before with ip } := by
      unfold Stack.set_acquiring4 at run
      cases medium : before.link.medium <;>
        simp only [medium, Bool.and_true, Bool.and_false] at native run <;>
        rw [native, Std.bind_ok] at run <;> exact (Library.ok_inj run).symm
    subst written
    refine ⟨valid.of_cache_eq rfl rfl, _, _, .inl ⟨staged.link, staged.targetTime, reached, ?_⟩,
      by simp [IpEvDeltaNoUnit]⟩
    change ip.host.now.val ≤ _
    rw [ip_set_acquiring4_keeps_now native]
    exact staged.clock
  · obtain ⟨valid', _, _, next⟩ := coldWildcardIngress_set_acquiring4 aligned valid run
    exact ⟨valid', _, _, .inr next, by simp [IpEvDeltaNoUnit]⟩

#print axioms ColdWildcardLowerAt.advance_time
#print axioms ColdWildcardLowerAt.acquiring

end StackGlue.Poll
