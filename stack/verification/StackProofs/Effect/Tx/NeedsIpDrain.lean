import FictionetStack.Groups.tx_Stack_needs_ip_drain
import IpLayer.Effect.Ip.Wake
import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Prepare
import LinkLayer.Lemmas.U64
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Tx.PrepareIp

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize}

/-- Saturated retries are due at the last callable time. -/
theorem identification_retry_due_eq (self : Stack R MB) :
    fictionet_layer_ip.Host.identification_retry_due (StackEffect.stackMem R MB)
      self.ip.host self.last_now =
      ok (decide (self.ip.host.ident4_wake.val ≠ 0 ∧
        IpEffect.identificationWake self.ip.host.ident4_wake ≤ self.last_now.val)) := by
  have top : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨cap, run, value⟩ := Library.ok_of_spec
    (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by scalar_tac))
  have capVal : cap.val = U64.max - 1 := by rw [value.1, top]; rfl
  have rawBound : self.ip.host.ident4_wake.val ≤ U64.max := by scalar_tac
  have capEq : self.last_now = cap ↔ self.last_now.val = cap.val :=
    ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩
  have idle : self.ip.host.ident4_wake = 0#u64 ↔ self.ip.host.ident4_wake.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have due : self.ip.host.ident4_wake ≤ self.last_now ↔
      self.ip.host.ident4_wake.val ≤ self.last_now.val := Iff.rfl
  simp only [fictionet_layer_ip.Host.identification_retry_due, run, Std.bind_ok,
    bne_iff_ne, ne_eq, idle, due, capEq, IpEffect.identificationWake]
  split_ifs <;> rw [Result.ok.injEq, Bool.eq_iff_iff] <;>
    simp only [decide_eq_true_eq, Bool.false_eq_true, true_iff, false_iff] <;> omega

/-- At the maximum clock even an idle send wake is due, so the combined
test agrees with the advertised deadline for every clock value. -/
theorem needs_ip_drain_eq (self : Stack R MB) :
    tx.Stack.needs_ip_drain self = (do
  let i ←
    fictionet_layer_ip.reasm.Reassembly.wake
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      self.ip.reasm
  let ident ← fictionet_layer_ip.Host.identification_wake
    (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
    self.ip.host
  ok ((((self.ip.host.icmp.len > 0#usize) || (i <= self.last_now)) ||
    (self.ip.host.want_wake <= self.last_now)) || (ident <= self.last_now))
  ) := by
  obtain ⟨ident, run, value⟩ :=
    IpEffect.identification_wake_effect (StackEffect.stackMem R MB) self.ip.host
  have ready := identification_retry_due_eq self
  dsimp only [StackEffect.stackMem] at run ready
  unfold tx.Stack.needs_ip_drain fictionet_layer_ip.reasm.Reassembly.wake
  have shortCircuit (other retry : Bool) :
      (if retry then ok true else ok other : Result Bool) = ok (other || retry) := by
    cases retry <;> cases other <;> rfl
  simp only [ready, run, Std.bind_ok, shortCircuit]
  have wantBound : self.ip.host.want_wake.val ≤ U64.max := by scalar_tac
  rw [Result.ok.injEq, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [← value]
  unfold IpEffect.identificationWake at value
  have hw : self.ip.host.want_wake ≤ self.last_now ↔ self.ip.host.want_wake.val ≤ self.last_now.val := Iff.rfl
  have hi : ident ≤ self.last_now ↔ ident.val ≤ self.last_now.val := Iff.rfl
  rw [hw, hi]
  constructor
  · rintro (h | ⟨_, due⟩)
    · exact Or.inl h
    · exact Or.inr due
  · rintro (h | due)
    · exact Or.inl h
    · split at value
      · exact Or.inl (Or.inr (by omega))
      · exact Or.inr ⟨by assumption, due⟩

end StackEffect.Tx

namespace StackDifftest

variable {R MB : Usize}

/-- Whenever `Ip.wake s.ip ≤ s.last_now` (whether from queued ICMP replies,
    expired reassembly slots, or a send or IPv4 identification retry),
    `tx.Stack.needs_ip_drain s` returns `ok true`. With no queued ICMP
    or expiring reassembly or routes, preparation clears a due send retry
    and leaves the IPv4 identification wake as the sole IP deadline. -/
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
        ∃ deadline,
          fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
            (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
            s'.ip = ok deadline ∧
          deadline.val = (if s'.ip.host.ident4_wake.val = 0 then U64.max
            else min s'.ip.host.ident4_wake.val (U64.max - 1))) := by
  let mem := StackEffect.stackMem R MB
  constructor
  · intro w hwake hdue
    obtain ⟨ident, identRun, identVal⟩ := IpEffect.identification_wake_effect mem s.ip.host
    obtain ⟨w', wakeRun, wake⟩ := IpEffect.ip_wake_effect mem s.ip
    rw [hwake, Result.ok.injEq] at wakeRun
    subst w'
    rw [StackEffect.Tx.needs_ip_drain_eq]
    unfold fictionet_layer_ip.reasm.Reassembly.wake
    dsimp only [mem] at identRun
    rw [Std.bind_ok, identRun, Std.bind_ok]
    by_cases hicmp : s.ip.host.icmp.len > 0#usize
    · simp [hicmp]
    · have empty : s.ip.host.icmp.len.val = 0 := by scalar_tac
      have atWake := wake.quiet empty
      rw [← identVal] at atWake
      by_cases hident : ident ≤ s.last_now
      · simp [hident]
      · by_cases hwant : s.ip.host.want_wake ≤ s.last_now
        · simp [hwant]
        · have hrem : s.ip.reasm.earliest ≤ s.last_now := by
            change s.ip.reasm.earliest.val ≤ s.last_now.val
            have hid : ¬ ident.val ≤ s.last_now.val := hident
            have hsw : ¬ s.ip.host.want_wake.val ≤ s.last_now.val := hwant
            omega
          simp [hrem]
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
    have callable : (Machines.callNow s.last_now).val < U64.max := by
      rw [IpLayerHost.callNow_val]
      have positive : 0 < U64.max := by simp [U64.max, U64.numBits]
      omega
    obtain ⟨hId, _, dueId, idleId⟩ := IpLayerExpire.prepare_identification_clock memInst h0
      (Machines.callNow s.last_now) callable
    have idFrame : hId = { h0 with now := hId.now, ident4_wake := hId.ident4_wake } := by
      by_cases due : IpLayerExpire.identificationDue h0 (Machines.callNow s.last_now)
      · obtain ⟨_, _, h⟩ := dueId due
        rw [h]
      · rw [idleId due]
    have hclk : ∃ h1, fictionet_layer_ip.Host.path_mtu_clock memInst hId (Machines.callNow s.last_now) = ok h1 ∧
        h1 = { hId with now := h1.now } := by
      rw [IpLayerPmtu.path_mtu_clock_eq]
      by_cases hact : hId.has_pmtu4 || hId.has_pmtu6
      · obtain ⟨eff, h1, htick⟩ := IpLayerHost.host_tick_val memInst hId (Machines.callNow s.last_now)
        exact ⟨h1, by simp [hact, htick.run], by rw [htick.host_eq]⟩
      · exact ⟨hId, by simp [hact], rfl⟩
    obtain ⟨h1, hclk_run, hclk_frame⟩ := hclk
    have hicmp1 : h1.icmp.len = 0#usize := by rw [hclk_frame, idFrame]; exact hicmp
    have hwant1 : h1.want_wake = core.num.U64.MAX := by rw [hclk_frame, idFrame]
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
      have tail : (do
        let h1' ← fictionet_layer_ip.Host.path_mtu_clock memInst hId (Machines.callNow s.last_now)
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
          ok (o, { s.ip with host := h2 })) = ok (none, ip1) := by
        rw [hclk_run, Std.bind_ok]
        unfold fictionet_layer_ip.icmp.Icmp.front
        simp only [hicmp1, show (0#usize != 0#usize) = false by decide, Bool.false_eq_true,
          ↓reduceIte, Std.bind_ok, ip1]
      rw [show { s.ip.host with want_wake := core.num.U64.MAX } = h0 from rfl]
      by_cases idle : h0.ident4_wake = 0#u64
      · have same : hId = h0 := idleId (fun due => due.1 (congrArg UScalar.val idle))
        rw [ite_eq_right (show ¬ (h0.ident4_wake != 0#u64) = true by simp [idle]), Std.bind_ok]
        change (fictionet_layer_ip.Host.path_mtu_clock memInst h0 (Machines.callNow s.last_now) >>= _) = _
        rw [← same]
        exact tail
      · have armed : (h0.ident4_wake != 0#u64) = true := by simp [idle]
        rw [ite_eq_left armed]
        obtain ⟨eff, ticked, step⟩ := IpLayerHost.host_tick_val memInst h0 (Machines.callNow s.last_now)
        have stepState (due : IpLayerExpire.identificationDue h0 (Machines.callNow s.last_now)) :
            hId = { ticked with ident4_wake := 0#u64 } := by
          obtain ⟨deadline, deadlineVal, eq⟩ := dueId due
          have deadlineEq : deadline = eff := UScalar.eq_of_val_eq (by
            rw [deadlineVal, step.eff_val, Nat.min_eq_left (by omega), Nat.max_comm])
          rw [eq, deadlineEq, step.host_eq]
        have nonzero : h0.ident4_wake.val ≠ 0 := fun eq => idle (UScalar.eq_of_val_eq eq)
        by_cases call : h0.ident4_wake ≤ Machines.callNow s.last_now
        · have same := stepState ⟨nonzero, Nat.le_trans call (Nat.le_max_left _ _)⟩
          change s.ip.host.ident4_wake ≤ Machines.callNow s.last_now at call
          rw [ite_eq_left call, step.run, Std.bind_ok]
          change Aeneas.Std.bind (ok _) _ = _
          rw [Std.bind_ok]
          change (fictionet_layer_ip.Host.path_mtu_clock memInst
            { ticked with ident4_wake := 0#u64 } (Machines.callNow s.last_now) >>= _) = _
          rw [← same]
          exact tail
        · by_cases current : h0.ident4_wake ≤ h0.now
          · have same := stepState ⟨nonzero, Nat.le_trans current (Nat.le_max_right _ _)⟩
            change ¬ s.ip.host.ident4_wake ≤ Machines.callNow s.last_now at call
            change s.ip.host.ident4_wake ≤ s.ip.host.now at current
            rw [ite_eq_right call, ite_eq_left current, step.run, Std.bind_ok]
            change Aeneas.Std.bind (ok _) _ = _
            rw [Std.bind_ok]
            change (fictionet_layer_ip.Host.path_mtu_clock memInst
              { ticked with ident4_wake := 0#u64 } (Machines.callNow s.last_now) >>= _) = _
            rw [← same]
            exact tail
          · have same : hId = h0 := idleId (by
              intro due
              have hc : ¬ h0.ident4_wake.val ≤ (Machines.callNow s.last_now).val := call
              have hh : ¬ h0.ident4_wake.val ≤ h0.now.val := current
              have := due.2
              omega)
            change ¬ s.ip.host.ident4_wake ≤ Machines.callNow s.last_now at call
            change ¬ s.ip.host.ident4_wake ≤ s.ip.host.now at current
            rw [ite_eq_right call, ite_eq_right current, Std.bind_ok]
            change (fictionet_layer_ip.Host.path_mtu_clock memInst h0 (Machines.callNow s.last_now) >>= _) = _
            rw [← same]
            exact tail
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
      rw [StackEffect.Tx.prepare_ip_eq, bind_triple_ok hloop, hsync, Std.bind_ok]
    refine ⟨s', hstack_prep, by change h1.want_wake = _; exact hwant1,
      by change _ ≤ h1.config.mtu.val; rw [hclk_frame, idFrame]; exact hmtu, ?_⟩
    obtain ⟨deadline, run, wake⟩ := IpEffect.ip_wake_effect mem s'.ip
    have empty : s'.ip.host.icmp.len.val = 0 := congrArg UScalar.val hicmp1
    have hmax := LinkLayerState.u64_max_val
    have identBound : IpEffect.identificationWake s'.ip.host.ident4_wake ≤ U64.max := by
      simp only [IpEffect.identificationWake]
      split <;> omega
    refine ⟨deadline, run, ?_⟩
    have hw := wake.quiet empty
    change deadline.val = min (IpEffect.identificationWake s'.ip.host.ident4_wake)
      (min h1.want_wake.val s.ip.reasm.earliest.val) at hw
    rw [hwant1, hreasm, hmax, Nat.min_self, Nat.min_eq_left identBound] at hw
    exact hw

end StackDifftest
