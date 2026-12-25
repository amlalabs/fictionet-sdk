import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_wrap
import IpLayer.Effect.Host.CacheHop4
import IpLayer.Top.SetNow

/-! # The fields `Ip::wrap` writes

Writing a header moves the clock, may fill or empty the last-route caches and
takes an IPv4 identification. Every other field of IP stays, a Redirect the
host holds among them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

private theorem wrap6_writes {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tos protocol hops : U8}
    {source destination : Array U8 16#usize} {out out' : Slice U8}
    (run : wrap6 mem host tos protocol hops source destination out = ok (after, out')) :
    ∃ last until_, after = { host with last6 := last, last6_until := until_ } := by
  unfold wrap6 at run
  iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  iterate 2
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
  cases (Library.ok_pair_inj run).1
  exact ⟨_, _, rfl⟩

/-- What a wrap leaves of IP. The clock is the later of the clock before and the call's time. A wrap
from an IPv4 source leaves the IPv6 cache. -/
theorem wrap_writes {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {send : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem ip now send out =
      ok (after, out')) :
    ∃ clock last4 until4 last6 until6 ident4,
      clock.val = max ip.host.now.val (Machines.callNow now).val ∧
      (∀ source, send.source = .V4 source → last6 = ip.host.last6 ∧ until6 = ip.host.last6_until) ∧
      after = { ip with host := { ip.host with
        now := clock, last4 := last4, last4_until := until4, last6 := last6, last6_until := until6,
        ident4 := ident4 } } := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at run
  obtain ⟨called, time, run⟩ := Library.bind_ok_inv run
  rw [Machines.call_time_eq] at time
  cases Library.ok_inj time
  obtain ⟨clock, pick, run⟩ := Library.bind_ok_inv run
  have later := IpLayerHost.later_clock_val pick
  obtain ⟨⟨config, _⟩, chosen, run⟩ := Library.bind_ok_inv run
  obtain rfl : config = ip.host.config := by split at chosen <;> exact (Library.ok_pair_inj chosen).1.symm
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · split at run
    · iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨host, cached, run⟩ := Library.bind_ok_inv run
      obtain ⟨last, until_, rfl⟩ : ∃ last until_,
          host = { ip.host with now := clock, last4 := last, last4_until := until_ } := by
        split at cached
        · exact cache_hop4_writes cached
        · cases Library.ok_inj cached; exact ⟨_, _, rfl⟩
      obtain ⟨df, _, run⟩ := Library.bind_ok_inv run
      cases df with
      | Set =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).1
        exact ⟨_, _, _, _, _, _, later, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
      | Clear =>
        iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        dsimp only [Std.uncurry] at run
        split at run
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run
          · cases (Library.ok_pair_inj run).1
            exact ⟨_, _, _, _, _, _, later, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            cases (Library.ok_pair_inj run).1
            exact ⟨_, _, _, _, _, _, later, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).1
          exact ⟨_, _, _, _, _, _, later, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
    · cases (Library.ok_pair_inj run).1
      exact ⟨_, _, _, _, _, _, later, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  · rename_i from6
    have not4 : ∀ source, send.source ≠ .V4 source := by simp [from6]
    split at run
    · cases (Library.ok_pair_inj run).1
      exact ⟨_, _, _, _, _, _, later, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
    · obtain ⟨host, moved, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, wrote, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
      obtain ⟨_, _, rfl⟩ := wrap6_writes wrote
      split at moved
      · have ahead := IpLayerHost.set_now_now_val mem _ _ _ moved
        rw [IpLayerHost.set_now_route_cache_eq] at moved
        cases Library.ok_inj moved
        refine ⟨_, _, _, _, _, ip.host.ident4, ahead.trans ?_, fun source from4 => (not4 source from4).elim, rfl⟩
        simp only [later, Machines.callNow_val]
        omega
      · cases Library.ok_inj moved
        exact ⟨_, _, _, _, _, ip.host.ident4, later, fun source from4 => (not4 source from4).elim, rfl⟩

end IpEffect
