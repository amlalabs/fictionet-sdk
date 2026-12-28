import IpLayer.Lemmas.ReportFramesAtClock
import CallTime
import RfcRefines
import StackProofs.Top.Glue.PollNativeV4Slot
import CoreProofs.Lemmas.Loop.Admissible
import Library
import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Lemmas.V6.Reasm.V6TimedOut
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_header
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_want
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_prepare
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_emit
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_unsent
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_deferred
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_lower_progress
import FictionetLayerIp.Groups.routes_earliest_expiry6_loop
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_wrap
import FictionetLayerIp.Groups.wrap6
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_deferred_for

/-! Pure native IP-layer clock preservation leaves (`ip.host.now ≤ bound` and
`ip.host.now = old`) for egress operations (`prepare`, `emit`, `wrap`,
`unsent`, `deferred_for`, `lower_progress`). Independent of `IpRel` and
configuration models. -/

open Aeneas Aeneas.Std Result fictionet_core

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

/-- The time of a call is never after the time it was told. -/
theorem call_time_val_le {now t : U64}
    (h : fictionet_core.layer.call_time now = ok t) : t.val ≤ now.val := by
  rw [Machines.call_time_eq] at h
  cases Library.ok_inj h
  rw [Machines.callNow_val]
  exact Nat.min_le_left _ _

private theorem ip_host_tick_clock_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now eff : U64} {bound : Nat}
    (ht : fictionet_layer_ip.Host.tick mem h now = ok (eff, h'))
    (hh : h.now.val ≤ bound) (hn : now.val ≤ bound) : h'.now.val ≤ bound := by
  unfold fictionet_layer_ip.Host.tick at ht
  obtain ⟨n1, hct, ht⟩ := Library.bind_ok_inv ht
  have h1 := call_time_val_le hct
  split at ht
  · cases (Library.ok_pair_inj ht).2; dsimp only; omega
  · cases (Library.ok_pair_inj ht).2; exact hh

private theorem ip_host_set_now_clock_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {bound : Nat}
    (hs : fictionet_layer_ip.Host.set_now mem h now = ok h')
    (hh : h.now.val ≤ bound) (hn : now.val ≤ bound) : h'.now.val ≤ bound := by
  unfold fictionet_layer_ip.Host.set_now at hs
  obtain ⟨n1, hct, hs⟩ := Library.bind_ok_inv hs
  have h1 := call_time_val_le hct
  obtain ⟨i, hi, hs⟩ := Library.bind_ok_inv hs
  have hi_le : i.val ≤ bound := by split at hi <;> (cases Library.ok_inj hi; omega)
  pop2 hs
  split at hs <;> (cases Library.ok_inj hs; dsimp only; omega)

/-- The report about a reassembly that ran out of time leaves the clock and the last IPv4 route. -/
private theorem timed_out_keeps {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {run : Result (fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)} (ran : run = ok h')
    (owed : run = Std.bind run fun r => ok (IpLayerTop.withOwedSameLimit4 h r)) :
    h'.now = h.now ∧ v4SlotOf h' = v4SlotOf h := by
  rw [ran, Std.bind_ok, ok.injEq] at owed
  rw [owed]
  exact ⟨rfl, rfl⟩

/-- `Ip.expire` leaves the clock at most at the later of itself and the time of the call, and the
IPv4 Redirect and the last IPv4 route as they were. -/
theorem ip_expire_keeps {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {bound : Nat}
    (h : fictionet_layer_ip.Ip.expire mem s now = ok s')
    (hs : s.host.now.val ≤ bound) (hn : Machines.callTime now ≤ bound) :
    s'.host.now.val ≤ bound ∧ v4SlotOf s'.host = v4SlotOf s.host := by
  have hLoop : ∀ (n1 : U64), n1.val ≤ bound →
      ∀ (ip : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize) res,
        fictionet_layer_ip.Ip.expire_loop mem ip n1 at_ = ok res →
        ip.host.now.val ≤ bound → res.1.now.val ≤ bound ∧ v4SlotOf res.1 = v4SlotOf ip.host := by
    intro n1 hn1
    apply fictionet_layer_ip.Ip.expire_loop.fixpoint_induct mem n1
      (motive := fun loop => ∀ ip at_ res, loop ip at_ = ok res →
        ip.host.now.val ≤ bound → res.1.now.val ≤ bound ∧ v4SlotOf res.1 = v4SlotOf ip.host)
    · exact Loop.answers_admissible2 _
    · intro loop ih ip at_ res hrun hip
      dsimp only at hrun
      split at hrun
      · pop hrun
        obtain ⟨ip1, hend, hrun⟩ := Library.bind_ok_inv hrun
        pop hrun
        have hip1 : ip1.host.now.val ≤ bound ∧ v4SlotOf ip1.host = v4SlotOf ip.host := by
          split at hend
          · unfold fictionet_layer_ip.Ip.end_slot at hend
            obtain ⟨n2, hct, hend⟩ := Library.bind_ok_inv hend
            have h2 := call_time_val_le hct
            obtain ⟨i, hi, hend⟩ := Library.bind_ok_inv hend
            have hi' : i.val ≤ bound := by
              split at hi <;> cases Library.ok_inj hi <;> omega
            have reached : (Machines.callNow n2).val ≤ i.val := by
              rw [Machines.callNow_val, IpLayerHost.later_clock_val hi]
              omega
            obtain ⟨slot, _, hend⟩ := Library.bind_ok_inv hend
            pop hend
            obtain ⟨h1', hh1, hend⟩ := Library.bind_ok_inv hend
            pop hend; cases Library.ok_inj hend
            split at hh1
            · cases hv : slot.key.version with
              | V4 =>
                rw [hv] at hh1
                obtain ⟨now_, slot4⟩ := timed_out_keeps hh1 (IpLayerMoves.v4_timed_out_at_clock_owed _ _ _ _ reached)
                exact ⟨by rw [now_]; dsimp only; omega, slot4⟩
              | V6 =>
                rw [hv] at hh1
                obtain ⟨now_, slot4⟩ := timed_out_keeps hh1 (IpLayerMoves.v6_timed_out_owed _ _ _ _ reached)
                exact ⟨by rw [now_]; dsimp only; omega, slot4⟩
            · cases Library.ok_inj hh1; exact ⟨by dsimp only; omega, rfl⟩
          · cases Library.ok_inj hend; exact ⟨hip, rfl⟩
        obtain ⟨now_, slot4⟩ := ih ip1 _ res hrun hip1.1
        exact ⟨now_, slot4.trans hip1.2⟩
      · cases Library.ok_inj hrun; exact ⟨hip, rfl⟩
  unfold fictionet_layer_ip.Ip.expire at h
  obtain ⟨n1, hct, h⟩ := Library.bind_ok_inv h
  have hn1 : n1.val ≤ bound := by
    rw [Machines.call_time_eq] at hct
    rw [← Library.ok_inj hct, Machines.callNow_val]; exact hn
  obtain ⟨⟨h0, t, t1, i, i1, i2, i3, i4, o, i5⟩, hrun, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases Library.ok_inj h
  exact hLoop n1 hn1 s 0#usize _ hrun hs

/-- An offered header is the head of the returned native ICMP queue. -/
theorem ip_prepare_some_front {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {header : layer.Header (fictionet_interface_packets.Frame U32)}
    (run : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      mem s now = ok (some header, s')) :
    fictionet_layer_ip.icmp.Icmp.front mem s'.host.icmp = ok (some header) := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at run
  obtain ⟨tick, _, run⟩ := Library.bind_ok_inv run
  iterate 5 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨ready, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨offered, front, run⟩ := Library.bind_ok_inv run
  cases offered with
  | none =>
    cases (Library.ok_pair_inj run).1
  | some unit =>
    simp only [lift, bind_ok] at run
    have unblocked {next}
        (clear : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
          mem ready = ok next)
        (result : ok (some unit, next) = ok (some header, s')) :
        fictionet_layer_ip.icmp.Icmp.front mem s'.host.icmp = ok (some header) := by
      unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at clear
      cases Library.ok_inj clear
      obtain ⟨head, state⟩ := Library.ok_pair_inj result
      rw [← head, ← state]
      exact front
    cases retry : ready.retry with
    | none =>
      simp only [retry] at run
      split at run
      · cases (Library.ok_pair_inj run).1
      · obtain ⟨head, state⟩ := Library.ok_pair_inj run
        rw [← head, ← state]
        exact front
    | some pair =>
      obtain ⟨hop, waiting⟩ := pair
      simp only [retry, Std.uncurry_apply_pair] at run
      obtain ⟨same, _, run⟩ := Library.bind_ok_inv run
      cases same with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨_, clear, result⟩ := Library.bind_ok_inv run
        exact unblocked clear result
      | true =>
        simp only [↓reduceIte] at run
        cases waiting with
        | OnLowerProgress => cases (Library.ok_pair_inj run).1
        | At time =>
          by_cases due : core.cmp.impls.OrdU64.max tick ready.host.now ≥ time
          · simp only [due, ↓reduceIte] at run
            obtain ⟨_, clear, result⟩ := Library.bind_ok_inv run
            exact unblocked clear result
          · simp only [due, ↓reduceIte] at run
            cases (Library.ok_pair_inj run).1

/-- `Ip.prepare` preserves `ip.host.now ≤ bound` whenever `now ≤ bound`. -/
theorem ip_prepare_clock_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {bound : Nat}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      mem s now = ok (o, s'))
    (hs : s.host.now.val ≤ bound) (hn : now.val ≤ bound) : s'.host.now.val ≤ bound := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at h
  obtain ⟨n1, hct, h⟩ := Library.bind_ok_inv h
  have hn1 : n1.val ≤ bound := (call_time_val_le hct).trans hn
  pop h; pop h
  obtain ⟨h0, hh0, h⟩ := Library.bind_ok_inv h
  have hh0_le : h0.now.val ≤ bound := by
    split at hh0
    · exact ip_host_set_now_clock_le hh0 hs hn1
    · cases Library.ok_inj hh0; exact hs
  obtain ⟨h1, hpmtu, h⟩ := Library.bind_ok_inv h
  have hh1_le : h1.now.val ≤ bound := by
    rw [IpLayerPmtu.path_mtu_clock_eq] at hpmtu
    split at hpmtu
    · obtain ⟨⟨_, h1'⟩, htick, hpmtu⟩ := Library.bind_ok_inv hpmtu
      simp only [Std.uncurry_apply_pair] at hpmtu
      cases Library.ok_inj hpmtu
      exact ip_host_tick_clock_le htick hh0_le hn1
    · cases Library.ok_inj hpmtu; exact hh0_le
  obtain ⟨h2, hsettle, h⟩ := Library.bind_ok_inv h
  have hh2_le : h2.now.val ≤ bound := by
    split at hsettle
    · unfold fictionet_layer_ip.Host.settle_owed at hsettle
      pop2 hsettle; pop hsettle; pop hsettle; pop hsettle; pop2 hsettle
      split at hsettle
      · obtain ⟨⟨_, h2'⟩, htick, hsettle⟩ := Library.bind_ok_inv hsettle
        simp only [Std.uncurry_apply_pair] at hsettle
        cases Library.ok_inj hsettle
        exact ip_host_tick_clock_le htick hh1_le hn1
      · cases Library.ok_inj hsettle; exact hh1_le
    · cases Library.ok_inj hsettle; exact hh1_le
  obtain ⟨s1, hexp, h⟩ := Library.bind_ok_inv h
  have hs1_le : s1.host.now.val ≤ bound := by
    split at hexp
    · obtain ⟨eff, heff, hexp⟩ := Library.bind_ok_inv hexp
      have heff_le : eff.val ≤ bound := by
        split at heff <;> (cases Library.ok_inj heff; first | exact hn1 | exact hh2_le)
      pop hexp; split at hexp
      · exact (ip_expire_keeps hexp hh2_le ((Nat.min_le_left ..).trans heff_le)).1
      · cases Library.ok_inj hexp; exact hh2_le
    · cases Library.ok_inj hexp; exact hh2_le
  obtain ⟨front, _, h⟩ := Library.bind_ok_inv h
  cases front with
  | none => cases (Library.ok_pair_inj h).2; exact hs1_le
  | some _ =>
    pop h
    cases hret : s1.retry with
    | none =>
      rw [hret] at h; dsimp only at h
      split at h <;> (cases (Library.ok_pair_inj h).2; exact hs1_le)
    | some p5 =>
      rw [hret] at h
      rcases p5 with ⟨_, retry⟩
      dsimp only at h
      pop h; split at h
      · cases retry with
        | At _ =>
          dsimp only at h
          split at h
          · obtain ⟨s2, hunb, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2
            unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at hunb
            cases Library.ok_inj hunb; exact hs1_le
          · cases (Library.ok_pair_inj h).2; exact hs1_le
        | OnLowerProgress => cases (Library.ok_pair_inj h).2; exact hs1_le
      · obtain ⟨s2, hunb, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at hunb
        cases Library.ok_inj hunb; exact hs1_le

/-- `Ip.emit` preserves `ip.host.now ≤ bound` whenever `now ≤ bound`. -/
theorem ip_emit_clock_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {bound : Nat}
    {out out' : Slice U8}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      mem s now out = ok (s', out'))
    (hs : s.host.now.val ≤ bound) (hn : now.val ≤ bound) : s'.host.now.val ≤ bound := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at h
  obtain ⟨⟨_, h1⟩, htick, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  pop h; pop h; pop2 h; cases (Library.ok_pair_inj h).1
  simpa only using ip_host_tick_clock_le htick hs hn

/-- `Ip.unsent` leaves `ip.host.now` unchanged. -/
theorem ip_unsent_keeps_now {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      mem s now why = ok s') : s'.host.now = s.host.now := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at h
  pop h; cases Library.ok_inj h; rfl

/-- `Ip.deferred_for` leaves `ip.host.now` unchanged. -/
theorem ip_deferred_for_keeps_now {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {retry : layer.Retry}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      mem s now retry = ok s') : s'.host.now = s.host.now := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at h
  obtain ⟨s1, hdef, h⟩ := Library.bind_ok_inv h
  have h1 : s1.host = s.host := by
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at hdef
    pop hdef; split at hdef <;> (cases Library.ok_inj hdef; rfl)
  obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
  cases o <;> (cases Library.ok_inj h; rw [h1])

/-- `Ip.lower_progress` leaves `ip.host.now` unchanged. -/
theorem ip_lower_progress_keeps_now {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
      mem s = ok s') : s'.host.now = s.host.now := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at h
  pop2 h; split at h
  · unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at h
    cases Library.ok_inj h; rfl
  · cases Library.ok_inj h; rfl

/-- `Host.path_mtu_clock` preserves `host.now ≤ bound` whenever `now ≤ bound`. -/
theorem ip_host_path_mtu_clock_le {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {bound : Nat}
    (hpmtu : fictionet_layer_ip.Host.path_mtu_clock mem h now = ok h')
    (hs : h.now.val ≤ bound) (hn : now.val ≤ bound) : h'.now.val ≤ bound := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at hpmtu
  split at hpmtu
  · obtain ⟨⟨_, h1'⟩, htick, hpmtu⟩ := Library.bind_ok_inv hpmtu
    simp only [Std.uncurry_apply_pair] at hpmtu
    cases Library.ok_inj hpmtu
    exact ip_host_tick_clock_le htick hs hn
  · cases Library.ok_inj hpmtu; exact hs

/-- `Ip.header` returns the IP state unchanged. -/
theorem ip_header_keeps_ip {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    {out : layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      mem s rq = ok (out, s')) : s' = s := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at h
  pop h; exact (Library.ok_pair_inj h).2.symm

/-- `Ip.want` leaves `ip.host.now` unchanged. -/
theorem ip_want_keeps_now {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      mem s now rq = ok s') : s'.host.now = s.host.now := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at h
  pop h; pop h; pop h
  split at h
  · pop h; pop h
    split at h
    · pop h; cases Library.ok_inj h; rfl
    · cases Library.ok_inj h; rfl
  · cases Library.ok_inj h; rfl

#print axioms ip_host_path_mtu_clock_le
#print axioms ip_header_keeps_ip
#print axioms ip_want_keeps_now
#print axioms ip_prepare_some_front
#print axioms ip_prepare_clock_le
#print axioms ip_emit_clock_le
#print axioms ip_unsent_keeps_now
#print axioms ip_deferred_for_keeps_now
#print axioms ip_lower_progress_keeps_now

end StackGlue.Poll
