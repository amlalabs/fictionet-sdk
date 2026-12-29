import IpLayer.Effect.HostNew
import IpLayer.Effect.New
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.IpLimits

/-! # What `Stack::configure` reads of an IP layer fresh from `Ip::new`

A new host has no Redirect, and it owes no message, so taking the Redirect and
rechecking the messages owed leave it as it is. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev ipMem (im : IpMemory) := StackEffect.Tx.ipMem im

theorem ip_new_redirect_unset {im : IpMemory} {ipArenas : im.Arenas} {config : fictionet_layer_ip.Config}
    {limits : fictionet_layer_ip.memory.Limits} {ip : StackEffect.StackIp im}
    (hnew : fictionet_layer_ip.Ip.new (ipMem im) config limits
      ipArenas = ok (some ip)) : ip.host.redirect4_set = false := by
  cases (IpEffect.ip_new_effect (ipMem im) _ _ _ _).mp hnew with
  | created _ _ _ _ hostNew _ hostEq _ =>
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect (ipMem im) _ _ _ _ _ _ _ _).mp hostNew
    rw [hostEq, host.outEq]
    rfl

/-- The first default route of each family is the one in use at the start. -/
theorem ip_new_first_defaults {im : IpMemory} {ipArenas : im.Arenas} {config : fictionet_layer_ip.Config}
    {limits : fictionet_layer_ip.memory.Limits} {ip : StackEffect.StackIp im}
    (hnew : fictionet_layer_ip.Ip.new (ipMem im) config limits
      ipArenas = ok (some ip)) :
    ip.host.default4 = 0#usize ∧ ip.host.default6 = 0#usize := by
  cases (IpEffect.ip_new_effect (ipMem im) _ _ _ _).mp hnew with
  | created _ _ _ _ hostNew _ hostEq _ =>
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect (ipMem im) _ _ _ _ _ _ _ _).mp hostNew
    rw [hostEq, host.outEq]
    exact ⟨rfl, rfl⟩

theorem take_redirect4_unset {im : IpMemory} (ip : StackEffect.StackIp im) (now : U64)
    (unset : ip.host.redirect4_set = false) :
    fictionet_layer_ip.Host.take_redirect4 (ipMem im) ip.host now = ok (none, ip.host) := by
  simp only [fictionet_layer_ip.Host.take_redirect4, unset, Bool.false_eq_true, ↓reduceIte]

theorem revalidate_empty_owed {im : IpMemory} (ip : StackEffect.StackIp im)
    (now : U64) (family : fictionet_layer_ip.reasm.Version) (empty : ip.host.icmp.len = 0#usize) :
    fictionet_layer_ip.Host.revalidate_owed (ipMem im) ip.host now family = ok ip.host := by
  unfold fictionet_layer_ip.Host.revalidate_owed
  simp only [lift, Std.bind_ok]
  rw [fictionet_layer_ip.Host.revalidate_owed_loop.eq_def]
  simp only [empty, lt_irrefl, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
  change ok { ip.host with icmp := { ip.host.icmp with len := 0#usize } } = ok ip.host
  rw [← empty]

end StackGlue.Poll
