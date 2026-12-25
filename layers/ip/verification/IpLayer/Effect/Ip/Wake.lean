import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_wake
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_want
import CallTime
import Library

/-! # `Ip::wake` (with `Ip::wake_deferred`), the one place proofs read it

An owed ICMP message uses a retry that still names its next hop. Without such a retry, timing
follows the deferral clock. The reassembly and send clocks remain available
while the message is waiting. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A retry requested by `want` survives preparation at the same call clock. -/
def RetryArmed (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (eff : Nat) : Prop :=
  h.want_wake = 0#u64 ∨ (h.want_wake ≠ core.num.U64.MAX ∧ eff < h.want_wake.val)

theorem want_later_armed_with_queue (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (later : Host.header_for mem s.host rq = ok .Later)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s') :
    RetryArmed s'.host (max (Machines.callNow now).val s.host.now.val) ∧ s'.host.icmp = s.host.icmp := by
  let eff : U64 := if Machines.callNow now > s.host.now then Machines.callNow now else s.host.now
  have effRun : (if Machines.callNow now > s.host.now then ok (Machines.callNow now)
      else ok s.host.now : Result U64) = ok eff := by dsimp only [eff]; split_ifs <;> rfl
  have effVal : eff.val = max (Machines.callNow now).val s.host.now.val := by
    dsimp only [eff]; split_ifs <;> scalar_tac
  have maxVal : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨threshold, cut, cutVal⟩ := Library.ok_of_spec
    (U64.sub_spec (x := core.num.U64.MAX) (y := 1000#u64) (by decide))
  have calculated : threshold.val = U64.max - 1000 := by rw [cutVal.1, maxVal]; rfl
  have fallback : ∀ h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6,
      (do let cut ← core.num.U64.MAX - 1000#u64
          if eff < cut then do
            let wake ← eff + 1000#u64
            ok { s with host := { h with want_wake := wake } }
          else ok { s with host := { h with want_wake := 0#u64 } }) = ok s' →
      h.icmp = s.host.icmp → RetryArmed s'.host eff.val ∧ s'.host.icmp = s.host.icmp := by
    intro h run queue
    rw [cut, bind_ok] at run
    split at run
    · rename_i early
      obtain ⟨wake, exactWake, after⟩ := Library.ok_of_spec
        (U64.add_spec (x := eff) (y := 1000#u64) (by
          have earlyVal : eff.val < threshold.val := early
          rw [calculated] at earlyVal
          change eff.val + 1000 ≤ U64.max
          omega))
      rw [exactWake, bind_ok, Result.ok.injEq] at run
      have woke : wake.val = eff.val + 1000 := by rw [after]; rfl
      rw [← run]
      refine ⟨Or.inr ⟨?_, by dsimp; omega⟩, queue⟩
      intro eq
      change wake = core.num.U64.MAX at eq
      rw [eq, maxVal] at woke
      have earlyVal : eff.val < threshold.val := early
      omega
    · rw [Result.ok.injEq] at run
      rw [← run]
      exact ⟨Or.inl rfl, queue⟩
  rw [← effVal]
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at ran
  rw [Machines.call_time_eq, bind_ok, later, bind_ok] at ran
  simp only [bind_ok, ↓reduceIte] at ran
  rw [effRun, bind_ok] at ran
  exact fallback s.host ran rfl

theorem want_later_armed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (later : Host.header_for mem s.host rq = ok .Later)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s') :
    RetryArmed s'.host (max (Machines.callNow now).val s.host.now.val) :=
  (want_later_armed_with_queue mem s s' now rq later ran).1

/-- The layer below deferred the front message at a clock IP's time has not
passed: `deferred_at` is set and not before `host.now`. -/
def DeferredLive (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  s.deferred_at.val ≠ U64.max ∧ s.host.now.val ≤ s.deferred_at.val

/-- The time after the deferral, stopping at `u64::MAX - 1`. -/
def deferredNext (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  if s.deferred_at.val < U64.max - 1 then s.deferred_at.val + 1 else U64.max - 1

private def earlier (a b : U64) : U64 := if a.val < b.val then a else b

private theorem run_earlier (a b : U64) :
    (if a.val < b.val then ok a else ok b : Result U64) = ok (earlier a b) := by
  unfold earlier
  split_ifs <;> rfl

/-- The next wake-up clock set by a waiting front message. -/
def wakeRetryAt (deferred : U64) (retry : Option fictionet_core.layer.Retry) : U64 :=
  match retry with
  | none => Machines.callNow (core.num.U64.saturating_add deferred 1#u64)
  | some (.At at_) => at_
  | some .OnLowerProgress => core.num.U64.MAX

/-- The earliest deadline while the front message is waiting. -/
def WakeAt (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : U64) : Result U64 :=
  ok (earlier s.host.want_wake (earlier s.reasm.earliest at_))

theorem wake_deferred_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (retry : Option fictionet_core.layer.Retry) :
    Ip.wake_deferred mem s retry = WakeAt s (wakeRetryAt s.deferred_at retry) := by
  unfold Ip.wake_deferred WakeAt wakeRetryAt
  cases retry with
  | none =>
    simp only [lift, bind_ok, Machines.call_time_eq]
    simp [reasm.Reassembly.wake, bind_ok, run_earlier]
  | some retry =>
    cases retry <;> simp [reasm.Reassembly.wake, bind_ok, run_earlier]

/-- The exact wake-up calculation, including failure from reading a queued message. -/
def ipWake (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Result U64 := do
  if s.host.icmp.len = 0#usize then
    ok (earlier s.host.want_wake s.reasm.earliest)
  else
    match s.retry with
    | none =>
      if s.deferred_at = core.num.U64.MAX ∨ s.deferred_at < s.host.now then ok 0#u64
      else WakeAt s (wakeRetryAt s.deferred_at none)
    | some (hop, retry) =>
      let front ← icmp.Icmp.front mem s.host.icmp
      match front with
      | none => ok 0#u64
      | some message =>
        let matchesHop ← icmp.same_hop hop message.requested.next_hop
        if matchesHop then WakeAt s (wakeRetryAt s.deferred_at (some retry)) else ok 0#u64

theorem ip_wake_exact (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ipWake mem s := by
  have priority : (0#usize : Usize) < s.host.icmp.len ↔ s.host.icmp.len ≠ 0#usize := by
    constructor <;> intro bound
    · intro zero; rw [zero] at bound; exact (lt_irrefl _) bound
    · have nonzero : s.host.icmp.len.val ≠ 0 := fun zero => bound (UScalar.eq_of_val_eq zero)
      scalar_tac
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake ipWake
  by_cases empty : s.host.icmp.len = 0#usize
  · simp [empty, reasm.Reassembly.wake, bind_ok, run_earlier]
  · have hp : s.host.icmp.len > 0#usize := priority.mpr empty
    simp only [hp, empty, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
    cases hr : s.retry with
    | none => simp only [wake_deferred_eq]
    | some p =>
      rcases p with ⟨hop, retry⟩
      simp only [wake_deferred_eq]
      rfl

private theorem earlier_val (a b : U64) : (earlier a b).val = min a.val b.val := by
  unfold earlier
  split <;> scalar_tac

theorem wake_at_value
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ w : U64)
    (run : WakeAt s at_ = ok w) :
    w.val = min s.host.want_wake.val (min s.reasm.earliest.val at_.val) := by
  unfold WakeAt at run
  rw [Result.ok.injEq] at run
  rw [← run]
  simp only [earlier_val]

/-- When the ICMP queue is empty, wake is the earliest of the clocks. -/
theorem ip_wake_quiet (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (quiet : s.host.icmp.len.val = 0) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      w.val = min s.host.want_wake.val s.reasm.earliest.val := by
  rw [ip_wake_exact]
  unfold ipWake
  have noIcmp : s.host.icmp.len = 0#usize := UScalar.eq_of_val_eq quiet
  simp only [noIcmp, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  rw [earlier_val]

/-- A readable front queue supplies the wake calculation even for a retained retry. -/
theorem ip_wake_readable (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (readable : ∃ front, icmp.Icmp.front mem s.host.icmp = ok front) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      w.val ≤ min s.host.want_wake.val s.reasm.earliest.val := by
  have waiting (at_ : U64) : ∃ w, WakeAt s at_ = ok w ∧ w.val ≤
      min s.host.want_wake.val s.reasm.earliest.val := by
    unfold WakeAt
    refine ⟨_, rfl, ?_⟩
    simp only [earlier_val]
    omega
  have ready : ∃ w, ok 0#u64 = ok w ∧ w.val ≤
      min s.host.want_wake.val s.reasm.earliest.val :=
    ⟨0#u64, rfl, Nat.zero_le _⟩
  rw [ip_wake_exact]
  unfold ipWake
  split
  · refine ⟨_, rfl, ?_⟩
    rw [earlier_val]
  · cases s.retry with
    | none =>
      change ∃ w, (if s.deferred_at = core.num.U64.MAX ∨ s.deferred_at < s.host.now then ok 0#u64
        else WakeAt s (wakeRetryAt s.deferred_at none)) = ok w ∧ _
      split
      · exact ready
      · exact waiting _
    | some p =>
      rcases p with ⟨hop, retry⟩
      obtain ⟨front, read⟩ := readable
      simp only [read, bind_ok]
      cases front with
      | none => exact ready
      | some unit =>
        have same : ∃ b, icmp.same_hop hop unit.requested.next_hop = ok b := by
          cases hop <;> cases unit.requested.next_hop <;>
            simp [icmp.same_hop, lift, bind_ok]
        obtain ⟨b, same⟩ := same
        change ∃ w, (do
          let isHop ← icmp.same_hop hop unit.requested.next_hop
          if isHop then WakeAt s (wakeRetryAt s.deferred_at (some retry)) else ok 0#u64) = ok w ∧ _
        rw [same, bind_ok]
        split
        · exact waiting _
        · exact ready

theorem ip_wake_finite_when_armed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (readable : ∃ front, icmp.Icmp.front mem s.host.icmp = ok front)
    {eff : Nat} (armed : RetryArmed s.host eff) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      w.val ≠ U64.max := by
  obtain ⟨w, run, bound⟩ := ip_wake_readable mem s readable
  refine ⟨w, run, ?_⟩
  have wantBound : w.val ≤ s.host.want_wake.val := by omega
  have positive : 0 < U64.max := by simp [U64.max, U64.numBits]
  rcases armed with zero | ⟨finite, _⟩
  · rw [zero] at wantBound
    change w.val ≤ 0 at wantBound
    omega
  · have wantMax : s.host.want_wake.val ≤ U64.max := by scalar_tac
    have notMax : s.host.want_wake.val ≠ U64.max := by
      intro eq
      apply finite
      apply UScalar.eq_of_val_eq
      have maxVal : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
      rwa [maxVal]
    omega

/-- What `wake` answers: the earliest of the clocks with nothing owed;
with a message owed and no retry, 0 unless the layer below deferred it at a
clock IP's time has not passed, and then the earliest of the time after the
deferral and the clocks; and never after the clocks. -/
structure IpWakeRun (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (w : U64) : Prop where
  quiet : s.host.icmp.len.val = 0 →
    w.val = min s.host.want_wake.val s.reasm.earliest.val
  owed : s.host.icmp.len.val ≠ 0 → s.retry = none → ¬ DeferredLive s → w.val = 0
  deferred : s.host.icmp.len.val ≠ 0 → s.retry = none → DeferredLive s →
    w.val = min (min (deferredNext s) s.reasm.earliest.val) s.host.want_wake.val
  bounded : w.val ≤
    min s.host.want_wake.val s.reasm.earliest.val

private theorem wake_effect_of_none (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (none : s.retry = none) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      (s.host.icmp.len.val ≠ 0 → ¬ DeferredLive s → w.val = 0) ∧
      (s.host.icmp.len.val ≠ 0 → DeferredLive s →
        w.val = min (min (deferredNext s) s.reasm.earliest.val) s.host.want_wake.val) := by
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  rw [ip_wake_exact]
  unfold ipWake
  by_cases hgt : s.host.icmp.len ≠ 0#usize
  · have hne : s.host.icmp.len.val ≠ 0 := by scalar_tac
    simp only [hgt, ↓reduceIte, none]
    by_cases hlive : DeferredLive s
    · have hd1 : ¬ s.deferred_at = core.num.U64.MAX := by
        intro h; apply hlive.1; rw [h, hmax64]
      have hd2 : ¬ s.deferred_at < s.host.now := by
        have := hlive.2; scalar_tac
      simp only [hd1, hd2, or_self, ↓reduceIte]
      let a := wakeRetryAt s.deferred_at Option.none
      have hav : a.val = deferredNext s := by
        unfold a wakeRetryAt deferredNext
        rw [Machines.callNow_val, Library.u64_saturating_add_val]
        have h1 : (1#u64 : U64).val = 1 := rfl
        rw [h1]
        split <;> omega
      rw [show wakeRetryAt s.deferred_at Option.none = a from rfl]
      unfold WakeAt
      refine ⟨_, rfl, fun _ h => absurd hlive h, fun _ _ => ?_⟩
      rw [earlier_val, earlier_val, hav]
      omega
    · have hd : (s.deferred_at = core.num.U64.MAX ∨ s.deferred_at < s.host.now) := by
        by_contra hc
        apply hlive
        refine ⟨fun h => hc (Or.inl (UScalar.eq_of_val_eq (by rw [h, hmax64]))), ?_⟩
        have : ¬ s.deferred_at < s.host.now := fun h => hc (Or.inr h)
        scalar_tac
      simp only [hd, ↓reduceIte]
      exact ⟨0#u64, rfl, fun _ _ => rfl, fun _ h => absurd h hlive⟩
  · have hzero : s.host.icmp.len = 0#usize := not_not.mp hgt
    have hz : s.host.icmp.len.val = 0 := by rw [hzero]; rfl
    simp only [hzero, ↓reduceIte]
    exact ⟨_, rfl, fun h => (h (by simp)).elim, fun h => (h (by simp)).elim⟩

/-- `wake` of a state whose owed queue can be read (as `IpInv` says it can):
it answers, as `IpWakeRun` says, for any retry. -/
theorem ip_wake_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (readable : ∃ front, icmp.Icmp.front mem s.host.icmp = ok front) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      IpWakeRun s w := by
  obtain ⟨w, run, bound⟩ := ip_wake_readable mem s readable
  have quiet : s.host.icmp.len.val = 0 →
      w.val = min s.host.want_wake.val s.reasm.earliest.val := by
    intro hz
    obtain ⟨w', run', value⟩ := ip_wake_quiet mem s hz
    rw [run, Result.ok.injEq] at run'
    rw [run', value]
  refine ⟨w, run, quiet, fun hz none => ?_, fun hz none => ?_, bound⟩
  · obtain ⟨w', run', owed, -⟩ := wake_effect_of_none mem s none
    rw [run, Result.ok.injEq] at run'
    rw [run']; exact owed hz
  · obtain ⟨w', run', -, deferred⟩ := wake_effect_of_none mem s none
    rw [run, Result.ok.injEq] at run'
    rw [run']; exact deferred hz

/-- `wake`'s answer is never after the reassemblies' wake-up. -/
theorem IpWakeRun.le_earliest {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : U64}
    (r : IpWakeRun s w) : w.val ≤ s.reasm.earliest.val :=
  r.bounded.trans (Nat.min_le_right _ _)

/-- `Ip.wake`'s answer is never after `Reassembly.wake`'s. -/
theorem IpWakeRun.le_reassembly_wake {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w due : U64} (r : IpWakeRun s w)
    (asked : reasm.Reassembly.wake mem s.reasm = ok due) : w.val ≤ due.val :=
  Library.ok_inj asked ▸ r.le_earliest

/-- While a message is deferred with no retry, `wake` is never after the next
time and never `u64::MAX`. -/
theorem IpWakeRun.deferred_le {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : U64}
    (r : IpWakeRun s w) (hz : s.host.icmp.len.val ≠ 0) (none : s.retry = none)
    (hl : DeferredLive s) :
    w.val ≤ deferredNext s ∧ w.val < U64.max := by
  have hpos : 0 < U64.max := by simp [U64.max, U64.numBits]
  rw [r.deferred hz none hl]
  unfold deferredNext; split_ifs <;> omega

theorem IpWakeRun.finite_of_armed {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : U64} {eff : Nat}
    (r : IpWakeRun s w) (armed : RetryArmed s.host eff) : w.val ≠ U64.max := by
  have positive : 0 < U64.max := by simp [U64.max, U64.numBits]
  have bound := r.bounded
  rcases armed with zero | ⟨finite, _⟩
  · rw [zero] at bound; change w.val ≤ min 0 _ at bound; omega
  · have hle : s.host.want_wake.val ≤ U64.max := by scalar_tac
    have hne : s.host.want_wake.val ≠ U64.max := by
      intro eq
      apply finite
      apply UScalar.eq_of_val_eq
      have maxVal : core.num.U64.MAX.val = U64.max := by
        simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
      rwa [maxVal]
    omega

/-- `Ip.want` writes the wake-up of a refused send and nothing else. -/
theorem want_only_updates_wake (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {tick : U64} {req : fictionet_interface_datagrams.IpSend U32 Unit}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      mem s tick req = ok s') :
    ∃ ww, s' = { s with host := { s.host with want_wake := ww } } := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
    at ran
  obtain ⟨now1, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨ans, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨b, _, ran⟩ := Library.bind_ok_inv ran
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    exact ⟨s.host.want_wake, (Library.ok_inj ran).symm⟩
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨eff, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨cut, _, ran⟩ := Library.bind_ok_inv ran
    by_cases early : eff < cut
    · simp only [early, ↓reduceIte] at ran
      obtain ⟨w, _, eq⟩ := Library.bind_ok_inv ran
      exact ⟨w, (Library.ok_inj eq).symm⟩
    · simp only [early, ↓reduceIte] at ran
      exact ⟨0#u64, (Library.ok_inj ran).symm⟩

end IpEffect
