import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollEntryTcpEventMtuSpec
import StackProofs.Top.Glue.PollConfiguredUdpBundle
import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor
import StackProofs.Top.Glue.PollReceivePrep

/-! # Cold builder-order initialization for `InterfaceOf`, `Tcp`, `Udp`, and `SocketSet`

Matches the exact call sequence of the Net builders (`net/src/iface/owned.rs::owned_on`
and `net/src/iface/arenas.rs::set_on`):
1. `InterfaceOf.new` produces an interface with `68 ≤ device_ip_mtu ≤ 65535`,
   `addressing = Addressing.NONE`, `changed = false`, `StackUdpSourcesValid`, and
   `stack.config_gen` having low bit `1` and clear `AUX_GEN_BIT`.
2. `Tcp.new` followed by optional `InstallsCookieKey` passes the TCP host directly
   to `SocketSet.new` without any preceding `Tcp.set_device_mtu`, leaving
   `device_mtu = 0#u32`.
3. `Udp.new` runs with cold `HostConfig` (`source4 = 0`, `source6 = 0`,
   `size4_max = 0`, `size6_max = 0`) and `UdpAddresses.NONE`, passing the UDP
   state directly to `SocketSet.new`.
4. `SocketSet.new` keeps original transport state and metadata (`config_gen = 0`,
   `payload4_max = Usize.MAX`, `payload6_max = Usize.MAX`, `tcp.count = 0`,
   `udp.count = 0`), establishes both `OpenResolutionRelWithSettle` /
   `TcpEventMtuOpenRel` at `0#u32` and `UdpConfiguredStableRel` (empty sending
   queue), and guarantees `needs_config_sync = ok true` before the first poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section ConfigGenLowBit

variable {R MB : Usize}

/-- A stack configuration generation always keeps bit 0 set (`≠ 0`) and clears
`AUX_GEN_BIT`, distinguishing it from a fresh `SocketSet`'s `config_gen = 0`
even after `AUX_GEN_BIT` is toggled by IPv4 bootstrap registration. -/
def StackConfigGenMarked (g : U64) : Prop :=
  g.bv.getLsbD 0 = true ∧ facade.has_aux_flag g = ok false

/-- Any socket-set generation whose low bit is clear (`0#u64` or
`0#u64 ||| AUX_GEN_BIT`) differs from every marked stack generation and forces
`needs_config_sync = ok true`. -/
theorem cold_config_gen_needs_sync {ssGen stackGen : U64}
    (hCold : ssGen.bv.getLsbD 0 = false) (hStack : StackConfigGenMarked stackGen) :
    ssGen ≠ stackGen ∧
    (ssGen != stackGen) = true ∧
    facade.needs_config_sync ssGen stackGen = ok true := by
  have hNe : ssGen ≠ stackGen := by
    intro hEq
    have hb := congrArg (fun v : U64 => v.bv.getLsbD 0) hEq
    rw [hCold, hStack.1] at hb
    cases hb
  have hMaskNe : ssGen &&& ~~~9223372036854775808#u64 ≠ stackGen := by
    intro hEq
    have hb := congrArg (fun v : U64 => v.bv.getLsbD 0) hEq
    have h0 : (ssGen &&& ~~~9223372036854775808#u64).bv.getLsbD 0 = false := by
      change (ssGen.bv &&& ~~~9223372036854775808#64).getLsbD 0 = false
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hCold, Bool.false_and]
    rw [h0, hStack.1] at hb
    cases hb
  refine ⟨hNe, bne_iff_ne.mpr hNe, ?_⟩
  unfold facade.needs_config_sync
  simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq]
  exact bne_iff_ne.mpr hMaskNe

/-- Toggling `AUX_GEN_BIT` via `facade.aux_gen_set` preserves low bit 0. -/
theorem aux_gen_set_keeps_low_bit {g g' : U64} {active : Bool}
    (hSet : facade.aux_gen_set g active = ok g') :
    g'.bv.getLsbD 0 = g.bv.getLsbD 0 := by
  unfold facade.aux_gen_set at hSet
  cases active with
  | true =>
    simp only [↓reduceIte, aux_gen_bit_ok, Std.bind_ok, ok.injEq] at hSet
    subst hSet
    change (g.bv ||| 9223372036854775808#64).getLsbD 0 = g.bv.getLsbD 0
    simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq] at hSet
    subst hSet
    change (g.bv &&& ~~~9223372036854775808#64).getLsbD 0 = g.bv.getLsbD 0
    simp

/-- `Stack.copied` produces a marked `config_gen` (bit 0 set, `AUX_GEN_BIT` clear). -/
theorem stack_copied_config_gen_marked {st st' : Stack R MB}
    (hCopied : Stack.copied st = ok st') :
    StackConfigGenMarked st'.config_gen := by
  unfold Stack.copied at hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied; obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨i11, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨i12, hi12, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨i13, hi13, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨i14, hi14, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨i15, hi15, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain rfl := Library.ok_inj hCopied
  rw [aux_gen_bit_ok, ok.injEq] at hi13
  subst hi13
  simp only [lift, ok.injEq] at hi12 hi14 hi15
  subst hi12 hi14 hi15
  refine ⟨?_, has_aux_flag_mask_aux (i11 ||| 1#u64)⟩
  change (((i11.bv : BitVec 64) ||| (1#u64.bv : BitVec 64)) &&&
    ~~~(9223372036854775808#u64.bv : BitVec 64)).getLsbD 0 = true
  simp

/-- `Stack.configure` preserves `StackConfigGenMarked` on both applied and
rejected returns. -/
theorem stack_configure_preserves_config_gen_marked {st st' : Stack R MB} {applied : Bool}
    {v4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {n4 : Usize}
    {v6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {n6 : Usize}
    {routing : Routing}
    (hBefore : StackConfigGenMarked st.config_gen)
    (hCfg : Stack.configure st v4 n4 v6 n6 routing = ok (applied, st')) :
    StackConfigGenMarked st'.config_gen := by
  unfold Stack.configure at hCfg
  obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
  obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
  obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
  obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
  obtain ⟨valid, _, hCfg⟩ := Library.bind_ok_inv hCfg
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hCfg
    obtain ⟨_, rfl⟩ := hCfg
    exact hBefore
  | true =>
    simp only [↓reduceIte] at hCfg
    obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg; obtain ⟨⟨_, _, _, _⟩, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg; obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg; obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg; obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg; obtain ⟨_, _, hCfg⟩ := Library.bind_ok_inv hCfg
    obtain ⟨stCop, hCop, hCfg⟩ := Library.bind_ok_inv hCfg
    have hMarked := stack_copied_config_gen_marked hCop
    rw [StackEffect.sync_link_due_eq] at hCfg
    split at hCfg
    · simp only [Std.bind_ok, ok.injEq, Prod.mk.injEq] at hCfg
      rw [← hCfg.2]; exact hMarked
    · simp only [Std.bind_ok, ok.injEq, Prod.mk.injEq] at hCfg
      rw [← hCfg.2]; exact hMarked

/-- Every interface created by `InterfaceOf.new` starts with a marked
`stack.config_gen`. -/
theorem iface_new_config_gen_marked {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (hNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    StackConfigGenMarked s.stack.config_gen := by
  unfold iface.InterfaceOf.new at hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew; obtain ⟨⟨_, _, _⟩, _, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew; obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
  obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew; obtain ⟨oStack, hStackNew, hNew⟩ := Library.bind_ok_inv hNew
  cases oStack with
  | none => cases (Prod.mk.inj (Library.ok_inj hNew)).1
  | some st0 =>
    obtain ⟨_, hSetLb, hNew⟩ := Library.bind_ok_inv hNew
    obtain ⟨_, hMtu32, hNew⟩ := Library.bind_ok_inv hNew
    simp only [lift, ok.injEq] at hMtu32; subst hMtu32
    obtain ⟨_, _, hNew⟩ := Library.bind_ok_inv hNew
    obtain ⟨hSome, _⟩ := Prod.mk.inj (Library.ok_inj hNew)
    cases Option.some.inj hSome
    rw [StackEffect.set_loopback_eq] at hSetLb; cases Library.ok_inj hSetLb
    rw [StackEffect.new_eq] at hStackNew
    obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
    obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
    split at hStackNew
    · cases Library.ok_inj hStackNew
    · obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
      obtain ⟨oLink, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
      cases oLink with
      | none => cases Library.ok_inj hStackNew
      | some _ =>
        obtain ⟨oIp, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
        cases oIp with
        | none => cases Library.ok_inj hStackNew
        | some _ =>
          obtain ⟨_, _, hStackNew⟩ := Library.bind_ok_inv hStackNew
          obtain ⟨⟨_, stCfg⟩, hCfg, hStackNew⟩ := Library.bind_ok_inv hStackNew
          cases Option.some.inj (Library.ok_inj hStackNew)
          have hOne : StackConfigGenMarked (1#u64) := by
            refine ⟨by decide, ?_⟩
            unfold facade.has_aux_flag
            simp only [aux_gen_bit_ok, Std.bind_ok, lift, ok.injEq]
            decide
          exact show StackConfigGenMarked st0.config_gen from
            stack_configure_preserves_config_gen_marked hOne hCfg

/-- Public `InterfaceOf.configure` preserves `StackConfigGenMarked` on both
applied and rejected returns. -/
theorem iface_configure_preserves_config_gen_marked {s s' : iface.InterfaceOf R MB}
    {addr : iface.Addressing} {applied : Bool}
    (hBefore : StackConfigGenMarked s.stack.config_gen)
    (hCfg : iface.InterfaceOf.configure s addr = ok (applied, s')) :
    StackConfigGenMarked s'.stack.config_gen := by
  unfold iface.InterfaceOf.configure at hCfg
  obtain ⟨⟨b, st'⟩, hSt, hTail⟩ := Library.bind_ok_inv hCfg
  have hM := stack_configure_preserves_config_gen_marked hBefore hSt
  change (if b = true then
      ok (true, { s with cx := { s.cx with addressing := addr }, changed := false, stack := st' })
    else ok (false, { s with stack := st' })) = ok (applied, s') at hTail
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTail
    obtain ⟨_, rfl⟩ := hTail
    exact hM
  | true =>
    simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at hTail
    obtain ⟨_, rfl⟩ := hTail
    exact hM

/-- Public `InterfaceOf.set_addressing` leaves `stack` (and its marked
`config_gen`) untouched while setting `changed = true` and replacing
`cx.addressing`. -/
theorem iface_set_addressing_fields {s s' : iface.InterfaceOf R MB} {addr : iface.Addressing}
    (hSet : iface.InterfaceOf.set_addressing s addr = ok s') :
    s' = { s with cx := { s.cx with addressing := addr }, changed := true } := by
  unfold iface.InterfaceOf.set_addressing at hSet
  exact (Library.ok_inj hSet).symm

/-- `InterfaceOf.routes_due` clears `changed`, applies `Stack.configure` to
`cx.addressing`, and preserves `StackConfigGenMarked`. -/
theorem iface_routes_due_preserves_config_gen_marked {s s' : iface.InterfaceOf R MB}
    (hBefore : StackConfigGenMarked s.stack.config_gen)
    (hDue : iface.InterfaceOf.routes_due s = ok s') :
    s'.changed = false ∧ s'.cx = s.cx ∧ s'.now = s.now ∧
    ∃ applied,
      Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
        s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (applied, s'.stack) ∧
      StackConfigGenMarked s'.stack.config_gen := by
  unfold iface.InterfaceOf.routes_due at hDue
  obtain ⟨⟨applied, st'⟩, hCfg, hTail⟩ := Library.bind_ok_inv hDue
  cases Library.ok_inj hTail
  exact ⟨rfl, rfl, rfl, applied, hCfg, stack_configure_preserves_config_gen_marked hBefore hCfg⟩

end ConfigGenLowBit

section ColdBuilderConstruction

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A fresh TCP host constructed by `Tcp.new` always starts with
`device_mtu = 0#u32`. -/
theorem tcp_new_device_mtu_zero
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {tcp₀ : fictionet_layer_tcp.Tcp TM B G C O}
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀)) :
    tcp₀.device_mtu = 0#u32 ∧
    fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₀ 0#u32 = ok tcp₀ := by
  rw [TcpEffect.Tcp.new_eq] at startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  split at startTcp
  · cases Library.ok_inj startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  split at startTcp
  · cases Library.ok_inj startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  dsimp only at startTcp
  split at startTcp
  · cases Library.ok_inj startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  split at startTcp
  · obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
    obtain rfl := Option.some.inj (Library.ok_inj startTcp)
    refine ⟨rfl, ?_⟩
    unfold fictionet_layer_tcp.Tcp.set_device_mtu
    rfl
  · cases Library.ok_inj startTcp

/-- Optional `InstallsCookieKey` preserves `device_mtu = 0#u32`, so installing
`0#u32` via `Tcp.set_device_mtu` is a definitional identity on the returned
host. -/
theorem installs_cookie_key_keeps_device_mtu_zero
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O} {cookieKey : Option TcpCookieKey}
    (hZero : tcp₀.device_mtu = 0#u32)
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey) :
    tcp₁.device_mtu = 0#u32 ∧
    fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ 0#u32 = ok tcp₁ := by
  have hEq : tcp₁.device_mtu = 0#u32 := by
    cases cookieKey with
    | none =>
      change tcp₁ = tcp₀ at installed
      rw [installed, hZero]
    | some k =>
      change fictionet_layer_tcp.Tcp.set_cookie_key Tcp tcp₀ { seed := k } = ok tcp₁ at installed
      rw [TcpEffect.set_cookie_key_eq] at installed
      obtain rfl := (Library.ok_inj installed).symm
      exact hZero
  refine ⟨hEq, ?_⟩
  unfold fictionet_layer_tcp.Tcp.set_device_mtu
  cases tcp₁
  simp only at hEq
  subst hEq
  rfl

/-- Exact cold UDP host fields produced by `Udp.new` when constructed from
`HostConfig.ZERO` (with any ephemeral key) and empty `UdpAddresses.NONE`. -/
theorem udp_new_cold_host_fields
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr}
    (hZero4 : udpHost.source4 = 0#u32)
    (hZero6 : udpHost.source6 = 0#u128)
    (hSize4 : udpHost.size4_max = 0#usize)
    (hSize6 : udpHost.size6_max = 0#usize)
    (hSrc4 : fictionet_layer_udp.source4_of (Udp).AddressListInst 0#u32 udpArenas.addresses = ok 0#u32)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState)) :
    udpState.source4 = 0#u32 ∧
    udpState.source6 = 0#u128 ∧
    udpState.size4_max = 0#usize ∧
    udpState.size6_max = 0#usize ∧
    udpState.addresses = udpArenas.addresses := by
  unfold fictionet_layer_udp.Udp.new at startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
    obtain ⟨s4Out, hs4Out, startUdp⟩ := Library.bind_ok_inv startUdp
    obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
    obtain rfl := Option.some.inj (Library.ok_inj startUdp)
    rw [hZero4] at hs4Out
    exact ⟨Library.ok_inj (hs4Out.symm.trans hSrc4), hZero6, hSize4, hSize6, rfl⟩
  · cases Library.ok_inj startUdp

/-- Exact cold builder-order initialization witness matching
`net/src/iface/owned.rs::owned_on` and `net/src/iface/arenas.rs::set_on`:
`InterfaceOf.new`, `Tcp.new` + optional `InstallsCookieKey` (no
`Tcp.set_device_mtu`), `Udp.new` with cold zero sources and sizes, and
`SocketSet.new` passed both fresh transports directly. -/
structure BuilderColdStart
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource)
    (dev dev' : D) (now : time.Instant)
    (id : U32) (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O)
    (tcpKey : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O) (tcpEntries : TE)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr)
    (udpState : fictionet_layer_udp.Udp UM U P Rows Addr) (udpEntries : UE)
    (caps : sockets.Capacities)
    (s : iface.InterfaceOf R MB) (ss : Sockets) : Prop where
  ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')
  startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst tcpCfg tcpArenas tcpKey =
    ok (some tcp₀)
  installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst tcp₀ tcp₁ cookieKey
  startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpHost udpArenas =
    ok (some udpState)
  udpZero4 : udpHost.source4 = 0#u32
  udpZero6 : udpHost.source6 = 0#u128
  udpSize4 : udpHost.size4_max = 0#usize
  udpSize6 : udpHost.size6_max = 0#usize
  udpAddrsNone :
    UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst udpArenas.addresses
      (addressListsOf fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE)
  sockNew : sockets.SocketSet.new tcp udp id (tcp₁, tcpEntries) (udpState, udpEntries) caps =
    ok (.Ok ss)

/-- Under empty `UdpAddresses.NONE`, `source4_of` for `0#u32` returns `0#u32`. -/
theorem source4_of_zero_none
    (udp : sockets.UdpMemory UM UE U P Rows Addr) {addrs : Addr}
    (hReads : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs
      (addressListsOf fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE)) :
    fictionet_layer_udp.source4_of udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst 0#u32 addrs =
      ok 0#u32 := by
  have h := UdpEffect.source4_of_eq hReads 0#u32
  rw [h]
  apply congrArg ok
  unfold UdpEffect.source4Of addressListsOf
    fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
  decide

/-- Extract all concrete cold-builder invariants directly from
`BuilderColdStart`, preserving every original TCP and UDP field and proving
that the first poll is forced to synchronize. -/
theorem initial_sockets_of_builder_cold
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {id : U32}
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {s : iface.InterfaceOf R MB} {ss : Sockets}
    (hTRows : RowsLawful TcpRows) (hURows : RowsLawful UdpRows)
    (hUEntries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (cold : BuilderColdStart driver tcp udp address linkSources ports dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss) :
    InitialSocketsFacts tcp udp tcp₁ udpState ss ∧
    PollSocketEntryInvariants tcp udp ss ∧
    UdpSocketTableInv udp ss.udp ∧
    PrefixUdp.socketReady udp ss ∧
    StackUdpSourcesValid s.stack ∧
    StackConfigGenMarked s.stack.config_gen ∧
    ss.tcp.host.device_mtu = 0#u32 ∧
    ss.udp.udp.source4 = 0#u32 ∧
    ss.udp.udp.source6 = 0#u128 ∧
    ss.udp.udp.size4_max = 0#usize ∧
    ss.udp.udp.size6_max = 0#usize ∧
    ss.udp.payload4_max = core.num.Usize.MAX ∧
    ss.udp.payload6_max = core.num.Usize.MAX ∧
    ss.config_gen = 0#u64 ∧
    ss.config_gen ≠ s.stack.config_gen ∧
    facade.needs_config_sync ss.config_gen s.stack.config_gen = ok true ∧
    dev' = dev ∧
    68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 := by
  have hFields := socket_set_new_fields cold.sockNew
  have hTcp0 := tcp_new_device_mtu_zero cold.startTcp
  have hTcp1 := installs_cookie_key_keeps_device_mtu_zero hTcp0.1 cold.installed
  have hInit := initial_sockets_of_new hTRows hURows cold.startTcp cold.installed hTcp1.2
    cold.startUdp cold.sockNew
  have hTable := (udpSocketTableInv_of_new hURows hUEntries cold.startUdp cold.sockNew).1
  have hUdpValid := iface_new_udpSourcesValid cold.ifaceNew
  have hMarked := iface_new_config_gen_marked cold.ifaceNew
  have hSrc4 := source4_of_zero_none udp cold.udpAddrsNone
  have hUdpCold := udp_new_cold_host_fields (udp := udp) cold.udpZero4 cold.udpZero6
    cold.udpSize4 cold.udpSize6 hSrc4 cold.startUdp
  have hSync := cold_config_gen_needs_sync (ssGen := ss.config_gen) (stackGen := s.stack.config_gen)
    (by rw [hFields.configGen]; decide) hMarked
  have fIface := iface_new_initial_facts driver address linkSources ports dev dev' now s cold.ifaceNew
  obtain ⟨_, _, _, _, larenas, link0, _, _, _, _, _, _, hLinkNew, _⟩ := fIface.readback
  have hMin := LinkEffect.link_new_device_mtu_min StackEffect.Tx.linkMem
    fictionet_layer_link.memory.Config.DEFAULT larenas _ _ linkSources s.cx.device_ip_mtu link0 hLinkNew
  have hMax := (LinkEffect.link_new_device_mtu StackEffect.Tx.linkMem
    fictionet_layer_link.memory.Config.DEFAULT larenas _ _ linkSources s.cx.device_ip_mtu link0 hLinkNew).2
  refine ⟨hInit, hInit.toPollSocketEntryInvariants, hTable, hTable.toSocketReady (_tcp := tcp),
    hUdpValid, hMarked,
    by rw [hFields.tcpHostEq]; exact hTcp1.1,
    by rw [hFields.udpLayerEq]; exact hUdpCold.1,
    by rw [hFields.udpLayerEq]; exact hUdpCold.2.1,
    by rw [hFields.udpLayerEq]; exact hUdpCold.2.2.1,
    by rw [hFields.udpLayerEq]; exact hUdpCold.2.2.2.1,
    hFields.udpPayload4Max, hFields.udpPayload6Max, hFields.configGen,
    hSync.1, hSync.2.2, fIface.devEq, hMin, hMax⟩

/-- Establish both cold TCP relations (`OpenResolutionRelWithSettle` and
`TcpEventMtuOpenRel` at `0#u32`, optional `cookieKey`) and the evolving UDP
bundle (`UdpConfiguredStableRel`, empty sending queue, zero sources and sizes)
directly from `BuilderColdStart`. -/
theorem builder_cold_tcp_udp_relations_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {id : U32}
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {s : iface.InterfaceOf R MB} {ss : Sockets}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (cold : BuilderColdStart driver tcp udp address linkSources ports dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss) :
    TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey 0#u32
      ss.tcp.host [] [] ∧
    TcpEventMtuOpenRel Tcp tcpLaws tcpCfg tcpKey cookieKey 0#u32 ss.tcp.host [] [] ∧
    ∃ (c : Cfg) (facts : Udp.Host.Facts) (n : Usize) (udpPack : UdpBundlePack Udp ss.udp.udp UdpConfiguredEvent),
      LayerFactsOf c facts ∧
      udpPack.r₄ = udpConfiguredForm facts c ∧
      udpPack.Rel₄ = UdpConfiguredStableRel Udp c facts n ∧
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] := by
  have hFields := socket_set_new_fields cold.sockNew
  have hTcp0 := tcp_new_device_mtu_zero cold.startTcp
  have hTcp1 := installs_cookie_key_keeps_device_mtu_zero hTcp0.1 cold.installed
  have hOpen := (tcp_new_open_resolution_with_settle_start tcpLaws.buf tcpLaws.runs tcpLaws.rows
    tcpLaws.owed cold.startTcp cold.installed hTcp1.2 (Or.inl rfl)).2.2
  have hEvt := TcpEventMtuOpenRel.of_fixed hOpen
  have hStartUdp' : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some ss.udp.udp) := by
    rw [hFields.udpLayerEq]; exact cold.startUdp
  obtain ⟨c, n, udpPack, hLf, hForm, hRel⟩ := udpConfiguredBundlePack_of_new udpLaws hStartUdp'
  rw [← hFields.tcpHostEq] at hOpen hEvt
  exact ⟨hOpen, hEvt, c, _, n, udpPack, hLf, hForm, hRel, hRel ▸ udpPack.start₄⟩

end ColdBuilderConstruction

section StorageSpecializations

variable {R MB : Usize} {D : Type} {driver : device.Device D}

/-- Borrowed `&mut [T]` cold builder specialization (any `boot` and optional
`cookieKey`) with zero storage-law premises. -/
theorem builder_cold_start_borrowed (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {id : U32}
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : AppBorrowUdpArenas} {udpState : AppBorrowUdpState}
    {udpEntries : Slice sockets.UdpEntry} {caps : sockets.Capacities}
    {s : iface.InterfaceOf R MB} {ss : AppBorrowSockets}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (udpZero4 : udpHost.source4 = 0#u32) (udpZero6 : udpHost.source6 = 0#u128)
    (udpSize4 : udpHost.size4_max = 0#usize) (udpSize6 : udpHost.size6_max = 0#usize)
    (udpAddrsNone : udpArenas.addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE)
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcp₁, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss)) :
    BuilderColdStart driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      address linkSources ports dev dev' now id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁
      tcpEntries udpCfg udpHost udpArenas udpState udpEntries caps s ss ∧
    ss.tcp.host.device_mtu = 0#u32 ∧
    ss.config_gen = 0#u64 ∧
    facade.needs_config_sync ss.config_gen s.stack.config_gen = ok true ∧
    TcpLayerTopJoin.OpenResolutionRelWithSettle borrowTcpMemory borrowTcpStorageLaws
      tcpCfg tcpKey cookieKey 0#u32 ss.tcp.host [] [] ∧
    TcpEventMtuOpenRel borrowTcpMemory borrowTcpStorageLaws tcpCfg tcpKey cookieKey
      0#u32 ss.tcp.host [] [] ∧
    ∃ (c : Cfg) (facts : Udp.Host.Facts) (n : Usize),
      LayerFactsOf c facts ∧
      UdpConfiguredStableRel (borrowUdpMemory boot) c facts n ss.udp.udp [] [] := by
  have hCold : BuilderColdStart driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      address linkSources ports dev dev' now id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁
      tcpEntries udpCfg udpHost udpArenas udpState udpEntries caps s ss :=
    { ifaceNew, startTcp, installed, startUdp, udpZero4, udpZero6, udpSize4, udpSize6,
      udpAddrsNone := by rw [udpAddrsNone]; exact ⟨rfl, rfl, rfl⟩,
      sockNew }
  have hInit := initial_sockets_of_builder_cold borrowTcpStorageLaws.rows (borrowUdpStorageLaws boot).rows
    (borrowUdpEntriesLawful boot) hCold
  obtain ⟨hOpen, hEvt, c, facts, n, _, hLf, _, _, hUdpRel⟩ :=
    builder_cold_tcp_udp_relations_of_new borrowTcpStorageLaws (borrowUdpStorageLaws boot) hCold
  exact ⟨hCold, hInit.2.2.2.2.2.2.1, hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hOpen, hEvt, c, facts, n, hLf, hUdpRel⟩

/-- Owned `Vec<T>` cold builder specialization (any `boot` and optional
`cookieKey`) with zero storage-law premises. -/
theorem builder_cold_start_owned (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant} {id : U32}
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : AppVecUdpArenas} {udpState : AppVecUdpState}
    {udpEntries : alloc.vec.Vec sockets.UdpEntry} {caps : sockets.Capacities}
    {s : iface.InterfaceOf R MB} {ss : AppVecSockets}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (udpZero4 : udpHost.source4 = 0#u32) (udpZero6 : udpHost.source6 = 0#u128)
    (udpSize4 : udpHost.size4_max = 0#usize) (udpSize6 : udpHost.size6_max = 0#usize)
    (udpAddrsNone : udpArenas.addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE)
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcp₁, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss)) :
    BuilderColdStart driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      address linkSources ports dev dev' now id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁
      tcpEntries udpCfg udpHost udpArenas udpState udpEntries caps s ss ∧
    ss.tcp.host.device_mtu = 0#u32 ∧
    ss.config_gen = 0#u64 ∧
    facade.needs_config_sync ss.config_gen s.stack.config_gen = ok true ∧
    TcpLayerTopJoin.OpenResolutionRelWithSettle vecTcpMemory vecTcpStorageLaws
      tcpCfg tcpKey cookieKey 0#u32 ss.tcp.host [] [] ∧
    TcpEventMtuOpenRel vecTcpMemory vecTcpStorageLaws tcpCfg tcpKey cookieKey
      0#u32 ss.tcp.host [] [] ∧
    ∃ (c : Cfg) (facts : Udp.Host.Facts) (n : Usize),
      LayerFactsOf c facts ∧
      UdpConfiguredStableRel (vecUdpMemory boot) c facts n ss.udp.udp [] [] := by
  have hCold : BuilderColdStart driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      address linkSources ports dev dev' now id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁
      tcpEntries udpCfg udpHost udpArenas udpState udpEntries caps s ss :=
    { ifaceNew, startTcp, installed, startUdp, udpZero4, udpZero6, udpSize4, udpSize6,
      udpAddrsNone := by rw [udpAddrsNone]; exact ⟨rfl, rfl, rfl⟩,
      sockNew }
  have hInit := initial_sockets_of_builder_cold vecTcpStorageLaws.rows (vecUdpStorageLaws boot).rows
    (vecUdpEntriesLawful boot) hCold
  obtain ⟨hOpen, hEvt, c, facts, n, _, hLf, _, _, hUdpRel⟩ :=
    builder_cold_tcp_udp_relations_of_new vecTcpStorageLaws (vecUdpStorageLaws boot) hCold
  exact ⟨hCold, hInit.2.2.2.2.2.2.1, hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hOpen, hEvt, c, facts, n, hLf, hUdpRel⟩

/-- Connect `StandardOwnedSocketStartBeforeSync` directly into the generic
`BuilderColdStart` witness and both cold transport relations. -/
theorem standard_owned_before_sync_to_builder_cold
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource}
    {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpKey udpKey : Std.Array U8 32#usize}
    {ss : AppVecSockets}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (owned : StandardOwnedSocketStartBeforeSync id tcpKey udpKey ss) :
    ss.tcp.host.device_mtu = 0#u32 ∧
    ss.config_gen = 0#u64 ∧
    facade.needs_config_sync ss.config_gen s.stack.config_gen = ok true ∧
    TcpLayerTopJoin.OpenResolutionRelWithSettle vecTcpMemory vecTcpStorageLaws
      TcpLayerTopStart.defaultConfig tcpKey none 0#u32 ss.tcp.host [] [] ∧
    TcpEventMtuOpenRel vecTcpMemory vecTcpStorageLaws TcpLayerTopStart.defaultConfig tcpKey none
      0#u32 ss.tcp.host [] [] ∧
    ∃ (c : Cfg) (facts : Udp.Host.Facts) (n : Usize),
      LayerFactsOf c facts ∧
      UdpConfiguredStableRel (vecUdpMemory .Off) c facts n ss.udp.udp [] [] := by
  obtain ⟨_, tcp, udp, startTcp, startUdp, sockNew, hTcpEq, hUdpEq, hMtu0, _, _, _, _, _, _, _, hIdle⟩ := owned
  have hMarked := iface_new_config_gen_marked ifaceNew
  have hSync := cold_config_gen_needs_sync (ssGen := ss.config_gen) (by rw [hIdle.generation]; decide) hMarked
  have hTcp0 := tcp_new_device_mtu_zero (tcp := vecTcpSocketsMemory) startTcp
  have hOpen := (tcp_new_open_resolution_with_settle_start (tcp := vecTcpSocketsMemory)
    vecTcpStorageLaws.buf vecTcpStorageLaws.runs vecTcpStorageLaws.rows vecTcpStorageLaws.owed
    startTcp (cookieKey := none) rfl hTcp0.2 (Or.inl rfl)).2.2
  have hEvt := TcpEventMtuOpenRel.of_fixed hOpen
  rw [← hUdpEq] at startUdp
  obtain ⟨c, n, udpPack, hLf, _, hRel⟩ := udpConfiguredBundlePack_of_new (vecUdpStorageLaws .Off) startUdp
  rw [← hTcpEq] at hOpen hEvt
  exact ⟨by rw [hTcpEq]; exact hMtu0, hIdle.generation, hSync.2.2, hOpen, hEvt, c, _, n, hLf,
    hRel ▸ udpPack.start₄⟩

end StorageSpecializations

#print axioms cold_config_gen_needs_sync
#print axioms aux_gen_set_keeps_low_bit
#print axioms stack_copied_config_gen_marked
#print axioms stack_configure_preserves_config_gen_marked
#print axioms iface_new_config_gen_marked
#print axioms iface_configure_preserves_config_gen_marked
#print axioms iface_set_addressing_fields
#print axioms iface_routes_due_preserves_config_gen_marked
#print axioms tcp_new_device_mtu_zero
#print axioms installs_cookie_key_keeps_device_mtu_zero
#print axioms udp_new_cold_host_fields
#print axioms source4_of_zero_none
#print axioms initial_sockets_of_builder_cold
#print axioms builder_cold_tcp_udp_relations_of_new
#print axioms builder_cold_start_borrowed
#print axioms builder_cold_start_owned
#print axioms standard_owned_before_sync_to_builder_cold

end StackGlue.Poll
