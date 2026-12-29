import StackProofs.Top.Glue.PollEntryIpConfigNative
import StackProofs.Top.Glue.PollEntryIpState
import IpLayer.Top.Inv.AddrFrame

/-! The two stages of IP's own setters in `Stack.configure`: before them the host is as the rules have it, and
between them each call changes the native state only (`IpConfigMode`, `IpConfigRel`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open IpLayerSix (installedSix)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 2: Evolving IP Config RFC & Two-Mode Staging Relation -/

section EvolvingConfig

/-- Events of the evolving IP configuration RFC: normal `Whole.Ev` host events
plus the 6 silent direct configuration stages of `applyIpRoutesCall`. -/
inductive IpConfigEv where
  | normal (ev : Whole.Ev)
  | clearAddrs4
  | add4 (cidr : Cidr4) (added : Bool)
  | setRouter4 (router4 : U32)
  | installRoutes (routes4 : List routes.Route4) (routes6 : List routes.Route6)
  | configured (clearedRedir clearedPmtu4 : Bool)
  | configure6 (now : U64) (addrs6 : List Cidr6) (router6 : U128)

def ipConfigHostLog (log : List IpConfigEv) : List Whole.Ev :=
  log.filterMap fun | .normal e => some e | _ => none

/-- Evolving IP RFC extending `Whole.wholeAnyIds4` with the 6 silent direct-configuration stages. -/
def ipConfigRfc (hosts : Whole.Hosts) (ch : Whole.Choices) :
    Machines.Rfc IpConfigEv Whole.Below Whole.Up Whole.FromTransport Whole.Down where
  Allowed log := (Whole.wholeAnyIds4 hosts ch).Allowed (ipConfigHostLog log)
  Finished log := (Whole.wholeAnyIds4 hosts ch).Finished (ipConfigHostLog log)
  below | .normal e => (Whole.wholeAnyIds4 hosts ch).below e | _ => []
  above | .normal e => (Whole.wholeAnyIds4 hosts ch).above e | _ => []
  up | .normal e => (Whole.wholeAnyIds4 hosts ch).up e | _ => []
  down | .normal e => (Whole.wholeAnyIds4 hosts ch).down e | _ => []
  time | .normal e => (Whole.wholeAnyIds4 hosts ch).time e | _ => none
  Due log t := (Whole.wholeAnyIds4 hosts ch).Due (ipConfigHostLog log) t
  controlOnly log b := (Whole.wholeAnyIds4 hosts ch).controlOnly (ipConfigHostLog log) b
  Defers | .normal e => (Whole.wholeAnyIds4 hosts ch).Defers e | _ => False
  Waits | .normal d, .normal e => (Whole.wholeAnyIds4 hosts ch).Waits d e | _, _ => False

variable {im : IpMemory}

/-- Two-mode invariant: `.stable` carries full `IpControlAt` at the live config;
`.staged` preserves the pre-change `baseAt` witness for preceding history
together with `IpConfigStable`, `IpLiveBounds`, and `Owes` on `ip.host.icmp`. -/
inductive IpConfigMode (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (ip : StackDriven.IpState im) (log : List Whole.Ev)
    (calls : List IpControlEv) (q : Whole.State) (liveOwed : List StackBoundary.Frame) : Prop where
  | stable (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
      (atIp : IpControlAt hosts c e4 e6 g4 g6 ctor ip log calls q) (owedEq : liveOwed = q.owed)
  | staged (baseC : Config) (baseE4 : List Cidr4) (baseE6 : Addresses6)
      (g4 : List U32) (g6 : List U128) (baseIp : StackDriven.IpState im)
      (baseAt : IpControlAt hosts baseC baseE4 baseE6 g4 g6 ctor baseIp log calls q)
      (stableFields : IpConfigStable baseIp ip) (bounds : IpLiveBounds ip)
      (owed : Owes (StackEffect.Tx.ipMem im) ip.host.icmp liveOwed)

structure IpConfigRelBody (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (ip : StackDriven.IpState im) (g₂ : List IpConfigEv) (h₂ : List IpControlEv)
    (q : Whole.State) (liveOwed : List StackBoundary.Frame) : Prop where
  mode : IpConfigMode hosts ctor ip (ipConfigHostLog g₂) h₂ q liveOwed
  kept : Kept (ipConfigRfc hosts ipChoices) ipControlReading g₂ h₂

def IpConfigRel (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (ip : StackDriven.IpState im) (g₂ : List IpConfigEv) (h₂ : List IpControlEv) : Prop :=
  ∃ q liveOwed, IpConfigRelBody hosts ctor ip g₂ h₂ q liveOwed

namespace IpConfigRelBody

variable {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
  {ip : StackDriven.IpState im} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
  {q : Whole.State} {liveOwed : List StackBoundary.Frame}

theorem bounds (r : IpConfigRelBody hosts ctor ip g₂ h₂ q liveOwed) : IpLiveBounds ip := by
  cases r.mode with
  | stable _ _ _ _ _ atIp _ => exact IpLiveBounds.of_ipInv atIp.inv
  | staged _ _ _ _ _ _ _ _ hb _ => exact hb

theorem live_owed (r : IpConfigRelBody hosts ctor ip g₂ h₂ q liveOwed) :
    Owes (StackEffect.Tx.ipMem im) ip.host.icmp liveOwed := by
  cases r.mode with
  | stable _ _ _ _ _ atIp hEq => rw [hEq]; exact atIp.inv.owed
  | staged _ _ _ _ _ _ _ _ _ ho => exact ho

end IpConfigRelBody

end EvolvingConfig

end StackGlue.Poll
