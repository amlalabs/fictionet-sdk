import StackProofs.Top.Glue.StepInside
import StackProofs.Top.Glue.PollReturnsSyncSockets
import IpLayer.Top.Inside.Receives
import IpLayer.Top.Routed.PathRoom4
import StackProofs.Effect.UdpMaxSizes
import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollEntryIpSettingNative
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import StackProofs.Top.Glue.PollEntryIpNativeHeaderBase
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Lemmas.IpLessons
import StackProofs.Top.Glue.PollReturnsCopied
import StackProofs.Top.Glue.UdpSourced

/-! # `set_any_ip` and `udp_max_sizes` return

`set_any_ip` checks the next hop of every control message that IP owes, for both families, and
then copies IP's addresses and sizes for the sockets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip (Cidr4 Cidr6)
open IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section Copy

variable {im : IpMemory}

/-- What the calls of the interface read of IP's state, whatever its history is. -/
structure IpTablesRead (ip : StackDriven.IpState im) : Prop where
  bounds : IpLiveBounds ip 68
  owed : ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem im) ip.host.icmp frames
  payload4 : ip.host.payload_max.1.val = ip.host.config.mtu.val - 20
  payload6 : ip.host.payload_max.2.val ≤ 65535
  sizes4 : ∀ now query, ∃ sizes, fictionet_layer_ip.Ip.max_sizes4 (StackEffect.Tx.ipMem im) ip now query = ok sizes
  sizes6 : ∀ target, ∃ sizes, fictionet_layer_ip.Ip.max_sizes6 (StackEffect.Tx.ipMem im) ip target = ok sizes
  path4 : ∀ target, ∃ most, fictionet_layer_ip.Host.payload_max4 (StackEffect.Tx.ipMem im) ip.host target = ok most ∧
    most.val + 20 ≤ 65535
  path6 : ∀ target, ∃ most, fictionet_layer_ip.Host.payload_max6 (StackEffect.Tx.ipMem im) ip.host target = ok most ∧
    most.val + 40 ≤ 65575

theorem IpNativeUnifiedRel.tablesRead {c₀ : fictionet_layer_ip.Config} {e4₀ : List Cidr4} {g4 : List U32}
    {g6 : List U128} {six₀ : StartSix} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}
    {ip : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpLayerTop.IpEv}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) : IpTablesRead ip := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := live
  have whole := at_.inv
  refine ⟨whole.nativeBounds.toLiveBounds, ⟨_, whole.owed⟩, by rw [whole.cfgEq]; exact whole.pmax.payload4,
    by rw [whole.pmax.payload6]; exact Nat.min_le_right _ _, ?_, ?_, ?_, ?_⟩
  · intro now query
    obtain ⟨sizes, run, -⟩ := whole.routed.max_sizes4_receives now query
    exact ⟨sizes, run⟩
  · intro target
    obtain ⟨sizes, run, -⟩ := whole.routed.max_sizes6_receives target
    exact ⟨sizes, run⟩
  · intro target
    obtain ⟨most, run, -, cap⟩ := whole.routed.path_room4 target
    exact ⟨most, run, cap.trans whole.nativeBounds.toLiveBounds.mtuLe⟩
  · intro target
    obtain ⟨most, run, cap⟩ := whole.payload_max6_at _ (fun _ => at_.aged) target [] 0
    exact ⟨most, run, cap.trans_le (Nat.min_le_left _ _)⟩

theorem stack_set_any_ip_returns {s : stackOn! lm im} (reads : IpTablesRead s.ip) (on : Bool) :
    ∃ next, Stack.set_any_ip lm.mem im.mem s on = ok next := by
  obtain ⟨frames, owed⟩ := reads.owed
  have bounds := reads.bounds
  let host : StackDifftest.StackHost im :=
    { s.ip.host with config := { s.ip.host.config with any_ip := on } }
  have reads := ipAdmissionView_reads host bounds.v4Len bounds.v6Len
  obtain ⟨host4, run4, _, _, _, owes4, reads4⟩ :=
    reads.recheck_run bounds.memLaws s.last_now .V4 owed
  obtain ⟨host6, run6, _⟩ := reads4.recheck_run bounds.memLaws s.last_now .V6 owes4
  unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip
  rw [show fictionet_layer_ip.Host.revalidate_owed _ _ s.last_now .V4 = ok host4 from run4, Std.bind_ok,
    show fictionet_layer_ip.Host.revalidate_owed _ host4 s.last_now .V6 = ok host6 from run6, Std.bind_ok,
    IpEffect.ip_unblocked_effect, Std.bind_ok]
  exact stack_copied_returns _

end Copy

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

theorem PublicReached.ipRead (reached : PublicReached p before m) : IpTablesRead before.ifaceState.stack.ip :=
  IpNativeUnifiedRel.tablesRead (ip := before.ifaceState.stack.ip) reached.lower.lower.ip

theorem PublicReached.sourceFor_returns (reached : PublicReached p before m) (remote : addresses.Address) :
    (PublicAsk.sourceFor remote : PublicAsk p).Returns before :=
  source_for_returns reached.ipRead.bounds.sixLen remote

theorem PublicReached.setAnyIp_returns (reached : PublicReached p before m) (set : AddressesSet p) (on : Bool) :
    (PublicAsk.setAnyIp on : PublicAsk p).Returns before := by
  change ∃ next told, iface.InterfaceOf.set_any_ip p.link.mem p.ip.mem p.tcp p.udp before.ifaceState on before.sockets = ok (next, told)
  obtain ⟨stack, sets⟩ := stack_set_any_ip_returns reached.ipRead on
  obtain ⟨told, syncs⟩ := reached.pollTables.sync_sockets set { before.ifaceState with stack }
  unfold iface.InterfaceOf.set_any_ip
  rw [sets, Std.bind_ok, syncs, Std.bind_ok]
  exact ⟨_, _, rfl⟩

theorem max_sizes_returns {im : IpMemory} {s : stackOn! lm im} (reads : IpTablesRead s.ip)
    (source remote : addresses.Address) (tos : U8)
    (home : ∃ home, tx.Stack.turns_back_at lm.mem im.mem s remote s.last_now = ok home) :
    ∃ sizes, Stack.udp_max_sizes lm.mem im.mem s source remote tos = ok sizes := by
  obtain ⟨_, turned⟩ := home
  cases remote with
  | V4 octets =>
    obtain ⟨_, asked⟩ := reads.sizes4 s.last_now _
    obtain ⟨answer, ran, _⟩ := StackEffect.udp_max_sizes_v4 source asked turned
    exact ⟨answer, ran⟩
  | V6 octets =>
    obtain ⟨_, asked⟩ := reads.sizes6 (core.num.U128.from_be_bytes octets)
    obtain ⟨answer, ran, _⟩ := StackEffect.udp_max_sizes_v6 source tos asked turned
    exact ⟨answer, ran⟩

theorem PublicReached.turnsBack_returns (reached : PublicReached p before m) (remote : addresses.Address) (now : U64) :
    ∃ home, tx.Stack.turns_back_at p.link.mem p.ip.mem before.ifaceState.stack remote now = ok home :=
  have ⟨_, _, _, _, _, _, at_⟩ := reached.lower.lower.ip
  have ⟨home, run, _⟩ := turns_back_at_kept at_.routedAt remote now
  ⟨home, (turns_back_at_any_limit ..).symm.trans run⟩

theorem PublicReached.udpMaxSizes_returns (reached : PublicReached p before m) (source remote : addresses.Address)
    (tos : U8) : (PublicAsk.udpMaxSizes source remote tos : PublicAsk p).Returns before :=
  max_sizes_returns reached.ipRead source remote tos (reached.turnsBack_returns remote _)

#print axioms PublicReached.setAnyIp_returns
#print axioms PublicReached.udpMaxSizes_returns
#print axioms PublicReached.sourceFor_returns

end StackGlue.Poll
