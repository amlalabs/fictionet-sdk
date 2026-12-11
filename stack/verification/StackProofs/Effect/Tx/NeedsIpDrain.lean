import FictionetStack.Groups.tx_Stack_needs_ip_drain
import LinkLayer.Effect.Prepare
import FictionetStack
import TcpLayer.Effect.Conn.Constants
import Link.Facts.Core
import Link.Facts.NdHost
import Ip.Facts.ProtoSpec
import IpLayer.Effect.ArenasFit
import IpLayer.Effect.HostNew
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.New
import StackProofs.Lemmas.IpInvCfgFrame
import IpLayer.Lemmas.Host.HostJoinGroup6
import IpLayer.Lemmas.V4.Refused
import IpLayer.Step.DropTo
import IpLayer.Step.Prepare
import IpLayer.Step.Send
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Failure
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Step.Nd.Core
import LinkLayer.Top.Nd.Bridge
import TcpProtoSpec
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Tx.PrepareIpLoop
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.PrepareIp

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

/-- Whenever `Ip.wake s.ip ≤ s.last_now` (whether from queued ICMP replies,
    expired reassembly slots, or an expired `want_wake` timer set after
    `Sending::Later`), `tx.Stack.needs_ip_drain s` returns `ok true`; and
    when `want_wake` is expired (`0 < want_wake ≤ last_now`) with no queued
    ICMP or expiring reassembly/routes, `tx.Stack.prepare_ip` clears
    `want_wake` to `U64.MAX` so `Ip.wake` never busy-polls at `last_now`,
    while keeping `FictionetSpec.Ip.ipv6MinMtu ≤ mtu` intact. -/
theorem needs_ip_drain_complete_rfc (s : Stack R MB) :
    (∀ w,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip = ok w →
      w.val ≤ s.last_now.val →
      tx.Stack.needs_ip_drain s = ok true) ∧
    (0 < s.ip.host.want_wake.val →
      s.ip.host.want_wake.val ≤ s.last_now.val →
      s.ip.host.icmp.len = 0#usize →
      s.ip.host.routes4_len = 0#usize →
      s.ip.host.routes6_len = 0#usize →
      s.ip.reasm.earliest = core.num.U64.MAX →
      FictionetSpec.Ip.ipv6MinMtu ≤ s.ip.host.config.mtu.val →
      ∃ s', tx.Stack.prepare_ip s = ok (none, s') ∧
        s'.ip.host.want_wake = core.num.U64.MAX ∧
        FictionetSpec.Ip.ipv6MinMtu ≤ s'.ip.host.config.mtu.val ∧
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          s'.ip = ok core.num.U64.MAX) := by
  constructor
  · intro w hwake hdue
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      fictionet_layer_ip.reasm.Reassembly.wake at hwake
    unfold tx.Stack.needs_ip_drain fictionet_layer_ip.reasm.Reassembly.wake
    simp only [Std.bind_ok]
    by_cases hicmp : s.ip.host.icmp.len > 0#usize
    · simp [hicmp]
    · simp only [hicmp, ↓reduceIte, Std.bind_ok] at hwake
      by_cases hlt : s.ip.host.want_wake < s.ip.reasm.earliest
      · simp only [hlt, ↓reduceIte, Result.ok.injEq] at hwake
        subst hwake
        have hle : s.ip.host.want_wake <= s.last_now := hdue
        simp [hle]
      · simp only [hlt, ↓reduceIte, Result.ok.injEq] at hwake
        subst hwake
        have hle : s.ip.reasm.earliest <= s.last_now := hdue
        simp [hle]
  · intro hpos hle hicmp hr4 hr6 hreasm hmtu
    have hwant_step :
        (if s.ip.host.want_wake != core.num.U64.MAX then do
            let eff ← if IpLayerHost.callNow s.last_now > s.ip.host.now then ok (IpLayerHost.callNow s.last_now)
              else ok s.ip.host.now
            if s.ip.host.want_wake = 0#u64 then
              let i1 ← core.num.U64.MAX - 1#u64
              if eff < i1 then eff + 1#u64 else ok i1
            else if s.ip.host.want_wake <= eff then ok core.num.U64.MAX else ok s.ip.host.want_wake
          else ok s.ip.host.want_wake) = ok core.num.U64.MAX := by
      by_cases hmax : s.ip.host.want_wake = core.num.U64.MAX
      · simp [hmax]
      · have hne_max : (s.ip.host.want_wake != core.num.U64.MAX) = true := by
          simp [hmax]
        have hne0 : ¬ (s.ip.host.want_wake = 0#u64) := by
          intro h0; rw [h0] at hpos; exact absurd hpos (by decide)
        simp only [hne_max, ↓reduceIte]
        have hle_c : s.ip.host.want_wake.val ≤ (IpLayerHost.callNow s.last_now).val := by
          rw [IpLayerHost.callNow_val]
          have hne : s.ip.host.want_wake.val ≠ U64.max := fun h =>
            hmax (UScalar.eq_of_val_eq (by rw [h, LinkLayerState.u64_max_val]))
          have hb : s.ip.host.want_wake.val ≤ U64.max := by scalar_tac
          omega
        by_cases hgt : IpLayerHost.callNow s.last_now > s.ip.host.now
        · have hle' : s.ip.host.want_wake <= IpLayerHost.callNow s.last_now := hle_c
          simp only [hgt, ↓reduceIte, Std.bind_ok, hne0, hle']
        · have hnow_ge : (IpLayerHost.callNow s.last_now).val ≤ s.ip.host.now.val := by
            have : ¬ (s.ip.host.now.val < (IpLayerHost.callNow s.last_now).val) := hgt; omega
          have hle' : s.ip.host.want_wake <= s.ip.host.now := by
            show s.ip.host.want_wake.val ≤ s.ip.host.now.val; omega
          simp only [hgt, ↓reduceIte, Std.bind_ok, hne0, hle']
    let h0 := { s.ip.host with want_wake := core.num.U64.MAX }
    let memInst := (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
    have hclk : ∃ h1, fictionet_layer_ip.Host.path_mtu_clock memInst h0 (Machines.callNow s.last_now) = ok h1 ∧
        h1 = { h0 with now := h1.now } := by
      rw [IpLayerPmtu.path_mtu_clock_eq]
      by_cases hact : h0.has_pmtu4 || h0.has_pmtu6
      · obtain ⟨eff, h1, htick⟩ := IpLayerHost.host_tick_val memInst h0 (Machines.callNow s.last_now)
        exact ⟨h1, by simp [hact, htick.run], by rw [htick.host_eq]⟩
      · exact ⟨h0, by simp [hact], rfl⟩
    obtain ⟨h1, hclk_run, hclk_frame⟩ := hclk
    have hicmp1 : h1.icmp.len = 0#usize := by rw [hclk_frame]; exact hicmp
    have hwant1 : h1.want_wake = core.num.U64.MAX := by rw [hclk_frame]
    let ip1 := { s.ip with host := h1 }
    have hprep :
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
          memInst s.ip s.last_now = ok (none, ip1) := by
      unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      rw [IpLayerHost.call_time_eq, Std.bind_ok, hwant_step]
      have hor0 : (0#usize ||| 0#usize) = 0#usize := by
        apply UScalar.eq_of_val_eq; simp [UScalar.val_or]
      have hne0 : ((s.ip.host.routes4_len ||| s.ip.host.routes6_len) != 0#usize) = false := by
        rw [hr4, hr6, hor0]; decide
      simp only [Std.bind_ok, lift, hne0, hreasm,
        show (core.num.U64.MAX != core.num.U64.MAX) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      change (do
        let h1' ← fictionet_layer_ip.Host.path_mtu_clock memInst h0 (Machines.callNow s.last_now)
        let h2 ← if (h1'.icmp.len != 0#usize) = true then
            fictionet_layer_ip.Host.settle_owed memInst h1' (Machines.callNow s.last_now)
          else ok h1'
        if (h2.icmp.len != 0#usize) = true then do
          let eff ← if Machines.callNow s.last_now > h2.now then ok (Machines.callNow s.last_now)
            else ok h2.now
          if s.ip.deferred_at = eff then ok (none, { s.ip with host := h2 })
          else do
            let o ← fictionet_layer_ip.icmp.Icmp.front memInst h2.icmp
            ok (o, { s.ip with host := h2 })
        else do
          let o ← fictionet_layer_ip.icmp.Icmp.front memInst h2.icmp
          ok (o, { s.ip with host := h2 })) = ok (none, ip1)
      rw [hclk_run, Std.bind_ok]
      unfold fictionet_layer_ip.icmp.Icmp.front
      simp only [hicmp1, show (0#usize != 0#usize) = false by decide, Bool.false_eq_true,
        ↓reduceIte, Std.bind_ok, ip1]
    have hloop_done : tx.Stack.prepare_ip_loop s.last_now s.link ip1 none true =
        ok (s.link, ip1, none) := by
      rw [StackEffect.Tx.prepare_ip_loop_eq]; simp
    have hloop : tx.Stack.prepare_ip_loop s.last_now s.link s.ip none false =
        ok (s.link, ip1, none) := by
      conv_lhs => rw [StackEffect.Tx.prepare_ip_loop_eq]
      dsimp only [memInst] at hprep
      simp only [Bool.false_eq_true, ↓reduceIte, hprep, Std.bind_ok]
      exact hloop_done
    let ld := if s.link.due < s.link.arp_due then s.link.due else s.link.arp_due
    let s' : Stack R MB := { s with link := s.link, ip := ip1, link_due := ld }
    have hsync : Stack.sync_link_due { s with link := s.link, ip := ip1 } = ok s' := by
      rw [StackEffect.sync_link_due_eq]
      by_cases hlt : s.link.due < s.link.arp_due <;> simp [s', ld, hlt]
    have hstack_prep : tx.Stack.prepare_ip s = ok (none, s') := by
      rw [StackEffect.Tx.prepare_ip_eq]
      rw [bind_triple_ok hloop, hsync, Std.bind_ok]
    refine ⟨s', hstack_prep, by change h1.want_wake = _; exact hwant1,
      by change _ ≤ h1.config.mtu.val; rw [hclk_frame]; exact hmtu, ?_⟩
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      fictionet_layer_ip.reasm.Reassembly.wake
    simp [s', ip1, hicmp1, hwant1, hreasm]

end StackDifftest

open Aeneas Aeneas.Std Result ControlFlow Error

namespace StackEffect.Tx

variable {R MB : Usize}

theorem needs_ip_drain_eq (self : Stack R MB) :
    tx.Stack.needs_ip_drain self = (do
  let i ←
    fictionet_layer_ip.reasm.Reassembly.wake
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      self.ip.reasm
  ok (((self.ip.host.icmp.len > 0#usize) || (i <= self.last_now)) ||
    (self.ip.host.want_wake <= self.last_now))
  ) := by
  rfl

end StackEffect.Tx
