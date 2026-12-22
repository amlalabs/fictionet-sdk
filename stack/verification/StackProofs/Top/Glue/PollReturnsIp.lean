import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollEntryIpSettingNative
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuOps
import StackProofs.Top.Glue.PollReturnsCopied

/-! # `set_any_ip` and `udp_max_sizes` return

`set_any_ip` checks the next hop of every control message that IP owes, for both families, and
then copies IP's addresses and sizes for the sockets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip (Cidr4 Cidr6)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

section Copy

variable {R MB : Usize}

/-- What the calls of the interface read of IP's state, whatever its history is. -/
structure IpTablesRead (ip : StackDriven.IpState R MB) : Prop where
  bounds : IpLiveBounds ip 68
  owed : ∃ frames, IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames
  payload4 : ip.host.payload_max.1.val = ip.host.config.mtu.val - 20
  paths4 : ∃ entries, IpLayerPmtu.Pmtu4View (StackEffect.Tx.ipMem R MB) ip.host entries
  paths6 : ∃ entries, IpLayerPmtu.Pmtu6View (StackEffect.Tx.ipMem R MB) ip.host entries
  payload6 : ip.host.payload_max.2.val ≤ 65535

theorem IpNativeUnifiedRel.tablesRead {c₀ : fictionet_layer_ip.Config} {e4₀ : List Cidr4} {g4 : List U32}
    {g6 : List U128} {six₀ : FictionetSpec.Ip.Host.Whole.Six} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpLayerTop.IpEv}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) : IpTablesRead ip := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := live
  have whole := at_.inv.toRoutedInv
  obtain ⟨entries4, view4, _⟩ := whole.pmtu4
  obtain ⟨entries6, view6, _⟩ := whole.pmtu
  exact ⟨whole.nativeBounds.toLiveBounds, ⟨_, whole.owed⟩, by rw [whole.cfgEq]; exact whole.pmax.payload4,
    ⟨entries4, view4⟩, ⟨entries6, view6⟩, by rw [whole.pmax.payload6]; exact Nat.min_le_right _ _⟩

theorem stack_set_any_ip_returns {s : Stack R MB} (reads : IpTablesRead s.ip) (on : Bool) :
    ∃ next, Stack.set_any_ip s on = ok next := by
  obtain ⟨frames, owed⟩ := reads.owed
  have bounds := reads.bounds
  let host : StackDifftest.StackHost R MB :=
    { s.ip.host with config := { s.ip.host.config with any_ip := on } }
  have reads := ipAdmissionView_reads host bounds.v4Len bounds.v6Len
  obtain ⟨host4, run4, _, count4, _, _, owes4, reads4⟩ :=
    reads.recheck_run bounds.memLaws s.last_now .V4 (frames.map fun frame => ((), frame))
      (by simpa [Function.comp_def] using owed) bounds.icmpCountHalf
  obtain ⟨host6, run6, _⟩ := reads4.recheck_run bounds.memLaws s.last_now .V6 _ owes4
    (by rw [count4]; exact bounds.icmpCountHalf)
  unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip
  rw [show fictionet_layer_ip.Host.revalidate_owed _ _ s.last_now .V4 = ok host4 from run4, Std.bind_ok,
    show fictionet_layer_ip.Host.revalidate_owed _ host4 s.last_now .V6 = ok host6 from run6, Std.bind_ok, Std.bind_ok]
  exact stack_copied_returns _

end Copy

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

theorem PublicReached.ipRead (reached : PublicReached p before m) : IpTablesRead before.ifaceState.stack.ip :=
  IpNativeUnifiedRel.tablesRead (ip := before.ifaceState.stack.ip) reached.lower.lower.ip

theorem PublicReached.setAnyIp_returns (reached : PublicReached p before m) (on : Bool) :
    (PublicAsk.setAnyIp on : PublicAsk p).Returns before := stack_set_any_ip_returns reached.ipRead on

private theorem max_sizes_returns {R MB : Usize} {s : Stack R MB} (reads : IpTablesRead s.ip)
    (source remote : addresses.Address) (tos : U8) : ∃ sizes, Stack.udp_max_sizes s source remote tos = ok sizes := by
  unfold Stack.udp_max_sizes
  cases remote with
  | V4 octets =>
    obtain ⟨entries, view⟩ := reads.paths4
    have run : ∀ query, ∃ answer, fictionet_layer_ip.Ip.max_sizes4 (StackEffect.Tx.ipMem R MB) s.ip s.last_now query =
        ok answer := fun query =>
      let ⟨answer, ran, _⟩ := max_sizes4_native_ge_68 _ _ s.last_now query reads.bounds.mtuGe reads.bounds.mtuLe
        reads.payload4 entries view
      ⟨answer, ran⟩
    cases source with
    | V4 from_ =>
      obtain ⟨⟨receive, send⟩, ran⟩ := run (core.num.U32.from_be_bytes from_, core.num.U32.from_be_bytes octets, tos)
      simp only [lift, Std.bind_ok]
      erw [ran]
      simp
    | V6 _ =>
      obtain ⟨⟨receive, send⟩, ran⟩ := run (0#u32, core.num.U32.from_be_bytes octets, tos)
      simp only [lift, Std.bind_ok]
      erw [ran]
      simp
  | V6 octets =>
    obtain ⟨entries, view⟩ := reads.paths6
    obtain ⟨send, sends, _⟩ := IpLayerPmtu.payload_max6_native (StackEffect.Tx.ipMem R MB) s.ip.host entries view
      (core.num.U128.from_be_bytes octets)
    obtain ⟨whole, lengths, _⟩ := IpLayerDatagramLength.length_val s.ip.reasm.data_max
    unfold fictionet_layer_ip.Ip.max_sizes6
    simp only [lift, Std.bind_ok]
    rw [show s.ip.host.payload_max = (s.ip.host.payload_max.1, s.ip.host.payload_max.2) from rfl]
    simp only [lengths, Std.bind_ok, sends, uncurry_apply_pair]
    split <;> simp only [Std.bind_ok] <;> split <;> simp

theorem PublicReached.udpMaxSizes_returns (reached : PublicReached p before m) (source remote : addresses.Address)
    (tos : U8) : (PublicAsk.udpMaxSizes source remote tos : PublicAsk p).Returns before :=
  max_sizes_returns reached.ipRead source remote tos

#print axioms PublicReached.setAnyIp_returns
#print axioms PublicReached.udpMaxSizes_returns

end StackGlue.Poll
