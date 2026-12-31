import IpLayer.Top.HostView
import IpLayer.Top.Multicast.ReportsKept
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Glue.PollEntryIpConfigNative
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollInstalledRoutes

/-! # Two IP values of the stack that read the same

The stack's IP keeps its tables in arrays, so its reading (`IpLayerTop.IpReads`) is `ipHostView`.
`SameSettled ip next` says the two readings agree in all that only a configuration and the setters
decide; `SameFitted` adds what is left of the rate limit of IPv4 error messages. Every call of IP
gives one of them through its statement in `IpLayer/Top/HostView.lean` (`SameSettled.of`,
`SameFitted.of`). The lemmas at the end say what the agreement is for the stack's own tables. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- What the stack's IP reads as: its four tables are arrays. -/
def ipHostView (host : StackIpHost im) : IpHostView :=
  tablesView host host.v4.to_slice host.v6.to_slice host.routes4.to_slice host.routes6.to_slice

theorem ip_reads (ip : StackDriven.IpState im) : IpReads (ipMem im) ip (ipHostView ip.host) :=
  IpReads.of_tables rfl rfl rfl rfl

/-- `next` reads as `ip` in all that only a configuration and the setters decide. -/
def SameSettled (ip next : StackDriven.IpState im) : Prop := (ipHostView ip.host).Settled (ipHostView next.host)

/-- `SameSettled`, and the same left of the rate limit of IPv4 error messages. -/
def SameFitted (ip next : StackDriven.IpState im) : Prop := (ipHostView ip.host).Fitted (ipHostView next.host)

theorem SameSettled.refl (ip : StackDriven.IpState im) : SameSettled ip ip := IpHostView.Settled.refl _

theorem SameSettled.trans {a b c : StackDriven.IpState im} (first : SameSettled a b) (second : SameSettled b c) :
    SameSettled a c := IpHostView.Settled.trans first second

theorem SameFitted.refl (ip : StackDriven.IpState im) : SameFitted ip ip := IpHostView.Fitted.refl _

theorem SameFitted.trans {a b c : StackDriven.IpState im} (first : SameFitted a b) (second : SameFitted b c) :
    SameFitted a c := IpHostView.Fitted.trans first second

theorem SameFitted.settled {ip next : StackDriven.IpState im} (same : SameFitted ip next) : SameSettled ip next :=
  IpHostView.Fitted.settled same

/-- What a call of IP keeps of its reading holds between the readings of the stack's two IP values. -/
theorem kept_of {kept : IpHostView → IpHostView → Prop} {ip next : StackDriven.IpState im}
    (keeps : Keeps kept (ipMem im) ip next) : kept (ipHostView ip.host) (ipHostView next.host) := by
  obtain ⟨after, read, held⟩ := keeps _ (ip_reads ip)
  cases read.unique (ip_reads next)
  exact held

theorem SameSettled.of {ip next : StackDriven.IpState im} (keeps : Keeps IpHostView.Settled (ipMem im) ip next) :
    SameSettled ip next := kept_of keeps

theorem SameFitted.of {ip next : StackDriven.IpState im} (keeps : Keeps IpHostView.Fitted (ipMem im) ip next) :
    SameFitted ip next := kept_of keeps

/-- A step that leaves every reading. -/
theorem SameFitted.of_reads {ip next : StackDriven.IpState im}
    (reads : ∀ view, IpReads (ipMem im) ip view → IpReads (ipMem im) next view) : SameFitted ip next :=
  .of (Keeps.of_reads IpHostView.Fitted.refl reads)

/-- Two IP values with one host read the same. -/
theorem SameFitted.of_host {ip next : StackDriven.IpState im} (same : next.host = ip.host) : SameFitted ip next := by
  unfold SameFitted
  rw [same]
  exact .refl _

/-- `next` reads as `ip` in all that only a configuration and the setters decide, and has the same reports due. -/
structure SameHeld (ip next : StackDriven.IpState im) : Prop where
  settled : SameSettled ip next
  groups : groupsRead next.host = groupsRead ip.host

theorem SameHeld.refl (ip : StackDriven.IpState im) : SameHeld ip ip := ⟨.refl ip, rfl⟩

theorem SameHeld.trans {a b c : StackDriven.IpState im} (first : SameHeld a b) (second : SameHeld b c) : SameHeld a c :=
  ⟨first.settled.trans second.settled, second.groups.trans first.groups⟩

theorem SameHeld.of_host {ip next : StackDriven.IpState im} (same : next.host = ip.host) : SameHeld ip next :=
  ⟨(SameFitted.of_host same).settled, congrArg groupsRead same⟩

variable {ip next : StackDriven.IpState im} {now : U64}

theorem arrive_held {below : fictionet_interface_packets.ToIp (Slice U8)} {taken}
    (run : (ipTakes im).arrive ip now below = ok (taken, next)) : SameHeld ip next :=
  ⟨(SameFitted.of (arrive_reads StackDriven.ipMem_laws run)).settled, arrive_groups StackDriven.ipMem_laws run⟩

theorem refused_held {why} (run : (ipTakes im).refused ip now why = ok next) : SameHeld ip next :=
  ⟨.of (refused_reads StackDriven.ipMem_laws run), refused_groups run⟩

theorem release_held {refused : Option (Option Refused)}
    (run : (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused (ipMem im)).release ip now refused = ok next) : SameHeld ip next :=
  ⟨.of (release_reads StackDriven.ipMem_laws run), release_groups run⟩

/-! ## What the agreement is for the stack's tables -/

/-- How many addresses and how many routes of each family IP has places for. -/
def tableLimits (host : StackIpHost im) := (host.address_limits, host.route_limits)

theorem address_limits_eq {host after : StackIpHost im} (same : tableLimits after = tableLimits host) :
    after.address_limits = host.address_limits :=
  congrArg Prod.fst same

/-- What the program set of IP and no protocol event writes: the groups joined, how many they are, and
`any_ip`. -/
def programSet (host : StackIpHost im) :=
  ((ipHostView host).groups4, (ipHostView host).groups6, (ipHostView host).groupCount, host.config.any_ip)

theorem SameSettled.routeLens {ip next : StackDriven.IpState im} (same : SameSettled ip next) :
    next.host.routes4_len = ip.host.routes4_len ∧ next.host.routes6_len = ip.host.routes6_len := by
  have count := Prod.mk.inj same.routeCount
  exact ⟨UScalar.eq_of_val_eq count.1, UScalar.eq_of_val_eq count.2⟩

theorem SameSettled.liveRoutes4_eq {ip next : StackDriven.IpState im} (same : SameSettled ip next) :
    liveRoutes4 next = liveRoutes4 ip := by
  simpa [ipHostView, tablesView, liveRoutes4] using IpHostView.Settled.routes4 same

theorem SameSettled.liveRoutes6_eq {ip next : StackDriven.IpState im} (same : SameSettled ip next) :
    liveRoutes6 next = liveRoutes6 ip := by
  simpa [ipHostView, tablesView, liveRoutes6] using IpHostView.Settled.routes6 same

theorem SameSettled.liveTables_eq {ip next : StackDriven.IpState im} (same : SameSettled ip next) :
    liveTables next = liveTables ip :=
  Prod.ext same.liveRoutes4_eq same.liveRoutes6_eq

theorem SameSettled.anyIp {ip next : StackDriven.IpState im} (same : SameSettled ip next) :
    next.host.config.any_ip = ip.host.config.any_ip := IpHostView.Settled.anyIp same

theorem SameSettled.mtu {ip next : StackDriven.IpState im} (same : SameSettled ip next) :
    next.host.config.mtu = ip.host.config.mtu := IpHostView.Settled.mtu same

theorem SameSettled.six {ip next : StackDriven.IpState im} (same : SameSettled ip next) :
    next.host.six.len = ip.host.six.len := UScalar.eq_of_val_eq same.configured6

theorem SameSettled.limits {ip next : StackDriven.IpState im} (same : SameSettled ip next) :
    tableLimits next.host = tableLimits ip.host := by
  have routes := Prod.mk.inj same.routeRoom
  have addresses := Prod.mk.inj same.addressRoom
  exact Prod.ext (Prod.ext (UScalar.eq_of_val_eq addresses.1) (UScalar.eq_of_val_eq addresses.2))
    (Prod.ext (UScalar.eq_of_val_eq routes.1) (UScalar.eq_of_val_eq routes.2))

theorem SameSettled.routeLimits {ip next : StackDriven.IpState im} (same : SameSettled ip next) :
    next.host.route_limits = ip.host.route_limits := congrArg Prod.snd same.limits

theorem SameSettled.programSet_eq {ip next : StackDriven.IpState im} (same : SameSettled ip next) :
    programSet next.host = programSet ip.host :=
  Prod.ext same.groups4 (Prod.ext same.groups6 (Prod.ext same.groupCount (IpHostView.Settled.anyIp same)))

theorem SameFitted.limit4_eq {ip next : StackDriven.IpState im} (same : SameFitted ip next) :
    next.host.limit4 = ip.host.limit4 := by
  have left : next.host.limit4.tokens.val = ip.host.limit4.tokens.val ∧
      next.host.limit4.last.val = ip.host.limit4.last.val := Prod.mk.inj same.errors4
  generalize next.host.limit4 = later at left ⊢
  generalize ip.host.limit4 = before at left ⊢
  cases later
  cases before
  cases UScalar.eq_of_val_eq left.1
  cases UScalar.eq_of_val_eq left.2
  rfl

/-- The installed routes are those of the applied addressing after a step that keeps the reading. -/
theorem InstalledRoutesFrom.of_same {before after : ifaceOn! lm im} {applied : iface.Addressing}
    (installed : InstalledRoutesFrom before applied) (keep : SameSettled before.stack.ip after.stack.ip) :
    InstalledRoutesFrom after applied := by
  obtain ⟨count4, count6⟩ := keep.routeLens
  have limits := keep.routeLimits
  have rows4 := keep.liveRoutes4_eq
  have rows6 := keep.liveRoutes6_eq
  unfold liveRoutes4 at rows4
  unfold liveRoutes6 at rows6
  unfold InstalledRoutesFrom InstalledContextRoutes at *
  simp only at installed ⊢
  rw [rows4, rows6, count4, count6, limits]
  exact installed

end StackGlue.Poll
