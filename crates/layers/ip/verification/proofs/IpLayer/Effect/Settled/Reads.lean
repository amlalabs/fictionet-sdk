import IpLayer.Effect.Host.Reading
import IpLayer.Effect.Settled.Host

/-! # Two hosts with the same settled part read the same in it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerTop

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

theorem HostReads.settled {mem : Mem} {host next : HostState} {view after : IpHostView}
    (before : HostReads mem host view) (later : HostReads mem next after) (same : SameSettled host next) :
    view.Settled after := by
  simp only [SameSettled, IpEffect.settled, Prod.mk.injEq] at same
  obtain ⟨table4, count4, table6, count6, routes, addresses, six, mtu, anyIp, groups4, joined4, groups6, joined6, -⟩ :=
    same
  obtain ⟨r4, read4, is4⟩ := before.routes4
  obtain ⟨q4, read4', is4'⟩ := later.routes4
  obtain ⟨r6, read6, is6⟩ := before.routes6
  obtain ⟨q6, read6', is6'⟩ := later.routes6
  rw [table4] at read4'
  rw [table6] at read6'
  cases Library.ok_inj (read4.symm.trans read4')
  cases Library.ok_inj (read6.symm.trans read6')
  exact {
    routes4 := by rw [is4', is4, count4]
    routes6 := by rw [is6', is6, count6]
    routeCount := by rw [later.routeCount, before.routeCount, count4, count6]
    routeRoom := by rw [later.routeRoom, before.routeRoom, routes]
    addressRoom := by rw [later.addressRoom, before.addressRoom, addresses]
    configured6 := by rw [later.configured6, before.configured6, six]
    mtu := by rw [later.config, before.config, mtu]
    anyIp := by rw [later.config, before.config, anyIp]
    groups4 := by rw [later.groups4, before.groups4, groups4, joined4]
    groups6 := by rw [later.groups6, before.groups6, groups6, joined6]
    groupCount := by rw [later.groupCount, before.groupCount, joined4, joined6] }

theorem HostReads.fitted {mem : Mem} {host next : HostState} {view after : IpHostView}
    (before : HostReads mem host view) (later : HostReads mem next after) (same : SameFit host next) :
    view.Fitted after :=
  ⟨before.settled later same.settled, by
    rw [later.errors4, before.errors4, show next.limit4 = host.limit4 from congrArg Prod.snd same]⟩

end IpEffect
