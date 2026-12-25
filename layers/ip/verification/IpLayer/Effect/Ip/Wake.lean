import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_wake
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_want
import CallTime
import IpLayer.Effect.Host.RouteEnd
import Library

/-! # `Ip::wake` (with `Ip::wake_deferred`), the one place proofs read it

An owed ICMP message uses a retry that still names its next hop. Without such a retry, timing
follows the deferral clock. The identification, reassembly and send
clocks remain available while the message is waiting. With static routes, the first end of one is a
wake too. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A retry requested by `want` survives preparation at the same call clock. -/
def RetryArmed (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (eff : Nat) : Prop :=
  (h.want_wake = 0#u64 ∨ (h.want_wake ≠ core.num.U64.MAX ∧ eff < h.want_wake.val)) ∨
    eff < h.ident4_wake.val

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
      refine ⟨Or.inl (Or.inr ⟨?_, by dsimp; omega⟩), queue⟩
      intro eq
      change wake = core.num.U64.MAX at eq
      rw [eq, maxVal] at woke
      have earlyVal : eff.val < threshold.val := early
      omega
    · rw [Result.ok.injEq] at run
      rw [← run]
      exact ⟨Or.inl (Or.inl rfl), queue⟩
  rw [← effVal]
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at ran
  rw [Machines.call_time_eq, bind_ok, later, bind_ok] at ran
  simp only [bind_ok, ↓reduceIte] at ran
  rw [effRun, bind_ok] at ran
  cases hs : rq.source <;> rw [hs] at ran
  · cases hd : rq.destination <;> rw [hd] at ran
    · obtain ⟨_, _, ran⟩ := Library.bind_eq_ok.mp ran
      obtain ⟨_, _, ran⟩ := Library.bind_eq_ok.mp ran
      obtain ⟨_, _, ran⟩ := Library.bind_eq_ok.mp ran
      obtain ⟨⟨c, p, t⟩, _, ran⟩ := Library.bind_eq_ok.mp ran
      change (if eff < t then _ else _) = ok s' at ran
      split at ran
      · rename_i laterId
        rw [Result.ok.injEq] at ran
        rw [← ran]
        exact ⟨Or.inr laterId, rfl⟩
      · exact fallback { s.host with config := c, path_mtu_entries := p, ident4_wake := t } ran rfl
    · exact fallback s.host ran rfl
  · exact fallback s.host ran rfl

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

/-- A full ID lifetime beyond the clock's range stays pending at the last callable time. -/
def identificationWake (deadline : U64) : Nat :=
  if deadline.val = 0 then U64.max else min deadline.val (U64.max - 1)

theorem identification_wake_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    ∃ t, Host.identification_wake mem h = ok t ∧ t.val = identificationWake h.ident4_wake := by
  have hmax : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have hn : h.ident4_wake.val ≤ U64.max := by scalar_tac
  unfold Host.identification_wake identificationWake
  by_cases hz : h.ident4_wake = 0#u64
  · rw [hz]
    exact ⟨core.num.U64.MAX, rfl, hmax⟩
  · have hzv : h.ident4_wake.val ≠ 0 := by
      intro he; apply hz; exact UScalar.eq_of_val_eq he
    by_cases he : h.ident4_wake = core.num.U64.MAX
    · obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
        (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by scalar_tac))
      have hiv' : i.val = U64.max - 1 := by
        rw [hiv.1, hmax]; rfl
      refine ⟨i, ?_, ?_⟩
      · rw [he]
        change core.num.U64.MAX - 1#u64 = ok i
        exact hi
      · rw [ite_eq_right hzv, he, hmax, hiv']; omega
    · have hlt : h.ident4_wake.val < U64.max := by
        by_contra! hle; apply he; exact UScalar.eq_of_val_eq (by omega)
      refine ⟨h.ident4_wake, ?_, by rw [ite_eq_right hzv]; omega⟩
      split
      · rename_i e; exact absurd e hz
      · rename_i e; exact absurd e he
      · rfl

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
def WakeAt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : U64) : Result U64 := do
  let ident ← Host.identification_wake mem s.host
  ok (earlier ident (earlier s.host.want_wake (earlier s.reasm.earliest at_)))

theorem wake_deferred_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (retry : Option fictionet_core.layer.Retry) :
    Ip.wake_deferred mem s retry = WakeAt mem s (wakeRetryAt s.deferred_at retry) := by
  unfold Ip.wake_deferred WakeAt wakeRetryAt
  cases retry with
  | none =>
    simp only [lift, bind_ok, Machines.call_time_eq]
    simp [reasm.Reassembly.wake, bind_ok, run_earlier]
  | some retry =>
    cases retry <;> simp [reasm.Reassembly.wake, bind_ok, run_earlier]

/-- IP's own timers (`Ip::wake_timers`), including failure from reading a queued message. -/
def ipWake (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Result U64 := do
  if s.host.icmp.len = 0#usize then
    let ident ← Host.identification_wake mem s.host
    ok (earlier ident (earlier s.host.want_wake s.reasm.earliest))
  else
    match s.retry with
    | none =>
      if s.deferred_at = core.num.U64.MAX ∨ s.deferred_at < s.host.now then ok 0#u64
      else WakeAt mem s (wakeRetryAt s.deferred_at none)
    | some (hop, retry) =>
      let front ← icmp.Icmp.front mem s.host.icmp
      match front with
      | none => ok 0#u64
      | some message =>
        let matchesHop ← icmp.same_hop hop message.requested.next_hop
        if matchesHop then WakeAt mem s (wakeRetryAt s.deferred_at (some retry)) else ok 0#u64

private theorem wake_timers_exact (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Ip.wake_timers mem s = ipWake mem s := by
  have priority : (0#usize : Usize) < s.host.icmp.len ↔ s.host.icmp.len ≠ 0#usize := by
    constructor <;> intro bound
    · intro zero; rw [zero] at bound; exact (lt_irrefl _) bound
    · have nonzero : s.host.icmp.len.val ≠ 0 := fun zero => bound (UScalar.eq_of_val_eq zero)
      scalar_tac
  unfold Ip.wake_timers ipWake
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

theorem no_routes_iff (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    (h.routes4_len ||| h.routes6_len) = 0#usize ↔ NoRoutes h := by
  unfold NoRoutes
  constructor
  · intro none_
    have bits := congrArg UScalar.val none_
    rw [UScalar.val_or] at bits
    obtain ⟨none4, none6⟩ := Nat.or_eq_zero_iff.mp bits
    exact ⟨UScalar.eq_of_val_eq none4, UScalar.eq_of_val_eq none6⟩
  · rintro ⟨none4, none6⟩
    rw [none4, none6]
    rfl

theorem ip_wake_exact (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (noRoutes : NoRoutes s.host) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ipWake mem s := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
  simp only [wake_timers_exact, lift, (no_routes_iff s.host).mpr noRoutes, bind_ok, ↓reduceIte]
  exact Std.bind_pure _

private theorem earlier_val (a b : U64) : (earlier a b).val = min a.val b.val := by
  unfold earlier
  split <;> scalar_tac

theorem wake_at_value
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ w : U64)
    (run : WakeAt mem s at_ = ok w) :
    w.val = min (identificationWake s.host.ident4_wake)
      (min s.host.want_wake.val (min s.reasm.earliest.val at_.val)) := by
  obtain ⟨ident, identRun, identVal⟩ := identification_wake_effect mem s.host
  unfold WakeAt at run
  rw [identRun, bind_ok, Result.ok.injEq] at run
  rw [← run]
  simp only [earlier_val, identVal]

private theorem timers_quiet (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (quiet : s.host.icmp.len.val = 0) :
    ∃ w, ipWake mem s = ok w ∧
      w.val = min (identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val) := by
  unfold ipWake
  have noIcmp : s.host.icmp.len = 0#usize := UScalar.eq_of_val_eq quiet
  obtain ⟨ident, identRun, identVal⟩ := identification_wake_effect mem s.host
  simp only [noIcmp, ↓reduceIte, identRun, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [earlier_val, earlier_val, identVal]

private theorem timers_readable (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (readable : ∃ front, icmp.Icmp.front mem s.host.icmp = ok front) :
    ∃ w, ipWake mem s = ok w ∧
      w.val ≤ min (identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val) := by
  obtain ⟨ident, identRun, identVal⟩ := identification_wake_effect mem s.host
  have waiting (at_ : U64) : ∃ w, WakeAt mem s at_ = ok w ∧ w.val ≤
      min (identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val) := by
    unfold WakeAt
    rw [identRun, bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [earlier_val, identVal]
    omega
  have ready : ∃ w, ok 0#u64 = ok w ∧ w.val ≤
      min (identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val) :=
    ⟨0#u64, rfl, Nat.zero_le _⟩
  unfold ipWake
  split
  · rw [identRun, bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [earlier_val, earlier_val, identVal]
  · cases s.retry with
    | none =>
      change ∃ w, (if s.deferred_at = core.num.U64.MAX ∨ s.deferred_at < s.host.now then ok 0#u64
        else WakeAt mem s (wakeRetryAt s.deferred_at none)) = ok w ∧ _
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
          if isHop then WakeAt mem s (wakeRetryAt s.deferred_at (some retry)) else ok 0#u64) = ok w ∧ _
        rw [same, bind_ok]
        split
        · exact waiting _
        · exact ready

private theorem timers_of_none (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (none : s.retry = none) :
    ∃ w, ipWake mem s = ok w ∧
      (s.host.icmp.len.val ≠ 0 → ¬ DeferredLive s → w.val = 0) ∧
      (s.host.icmp.len.val ≠ 0 → DeferredLive s →
        w.val = min (min (min (deferredNext s) s.reasm.earliest.val) s.host.want_wake.val)
          (identificationWake s.host.ident4_wake)) := by
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  obtain ⟨ident, identRun, identVal⟩ := identification_wake_effect mem s.host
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
      rw [identRun, bind_ok]
      refine ⟨_, rfl, fun _ h => absurd hlive h, fun _ _ => ?_⟩
      rw [earlier_val, earlier_val, earlier_val, identVal, hav]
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
    simp only [hzero, ↓reduceIte, identRun, bind_ok]
    exact ⟨_, rfl, fun h => (h (by simp)).elim, fun h => (h (by simp)).elim⟩

/-- `wake` is the earlier of IP's own timers and the first end of a static route. -/
private theorem wake_of_timers (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (routes : RoutesReadable mem s.host) {timers : U64}
    (run : ipWake mem s = ok timers) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧ w.val = min timers.val (routeEnd mem s.host) := by
  by_cases noRoutes : NoRoutes s.host
  · have le : timers.val ≤ U64.max := by scalar_tac
    exact ⟨timers, by rw [ip_wake_exact mem s noRoutes, run], by rw [routeEnd_none mem noRoutes]; omega⟩
  · obtain ⟨⟨table4, read4⟩, table6, read6⟩ := routes.resolve_left noRoutes
    obtain ⟨at_, ran, value⟩ := route_end_effect mem s.host read4 read6
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
    simp only [wake_timers_exact, run, lift, mt (no_routes_iff s.host).mp noRoutes, ran, bind_ok, ↓reduceIte]
    split
    · rename_i less
      have less : at_.val < timers.val := less
      exact ⟨at_, rfl, by omega⟩
    · rename_i less
      have less : ¬ at_.val < timers.val := less
      exact ⟨timers, rfl, by omega⟩

/-- What `wake` answers is not after IP's own timers, and with tables that can be read it is the earlier of them
and the first end of a static route. -/
theorem ip_wake_timers {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : U64}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w) :
    ∃ timers, ipWake mem s = ok timers ∧ w.val ≤ timers.val ∧
      (RoutesReadable mem s.host → w.val = min timers.val (routeEnd mem s.host)) := by
  have whole := run
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake at whole
  obtain ⟨timers, ran, whole⟩ := Library.bind_ok_inv whole
  rw [wake_timers_exact] at ran
  refine ⟨timers, ran, ?_, fun routes => ?_⟩
  · obtain ⟨_, _, whole⟩ := Library.bind_ok_inv whole
    split at whole
    · cases Library.ok_inj whole; exact Nat.le_refl _
    · obtain ⟨_, _, whole⟩ := Library.bind_ok_inv whole
      split at whole <;> cases Library.ok_inj whole
      · rename_i before; exact Nat.le_of_lt before
      · exact Nat.le_refl _
  · obtain ⟨_, again, value⟩ := wake_of_timers mem s routes ran
    cases Library.ok_inj (run.symm.trans again)
    exact value

/-- `wake` is at or before the first end of a static route. -/
theorem ip_wake_le_routeEnd (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (routes : RoutesReadable mem s.host) {w : U64}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w) : w.val ≤ routeEnd mem s.host := by
  obtain ⟨_, -, -, value⟩ := ip_wake_timers run
  rw [value routes]
  exact Nat.min_le_right _ _

/-- When the ICMP queue is empty, wake is the earliest of the clocks and the first end of a static
route. -/
theorem ip_wake_empty (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (routes : RoutesReadable mem s.host)
    (quiet : s.host.icmp.len.val = 0) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      w.val = min (routeEnd mem s.host)
        (min (identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val)) := by
  obtain ⟨timers, run, value⟩ := timers_quiet mem s quiet
  obtain ⟨w, ran, least⟩ := wake_of_timers mem s routes run
  exact ⟨w, ran, by omega⟩

/-- With no static route and an empty ICMP queue, wake is the earliest of the clocks. -/
theorem ip_wake_quiet (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (noRoutes : NoRoutes s.host)
    (quiet : s.host.icmp.len.val = 0) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      w.val = min (identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val) := by
  rw [ip_wake_exact mem s noRoutes]
  exact timers_quiet mem s quiet

/-- A readable front queue supplies the wake calculation even for a retained retry. -/
theorem ip_wake_readable (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (routes : RoutesReadable mem s.host)
    (readable : ∃ front, icmp.Icmp.front mem s.host.icmp = ok front) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      w.val ≤ min (identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val) := by
  obtain ⟨timers, run, bound⟩ := timers_readable mem s readable
  obtain ⟨w, ran, value⟩ := wake_of_timers mem s routes run
  exact ⟨w, ran, by omega⟩

theorem ip_wake_finite_when_armed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (routes : RoutesReadable mem s.host)
    (readable : ∃ front, icmp.Icmp.front mem s.host.icmp = ok front)
    {eff : Nat} (armed : RetryArmed s.host eff) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      w.val ≠ U64.max := by
  obtain ⟨w, run, bound⟩ := ip_wake_readable mem s routes readable
  refine ⟨w, run, ?_⟩
  have wantBound : w.val ≤ s.host.want_wake.val := by omega
  have identBound : w.val ≤ identificationWake s.host.ident4_wake := by omega
  have positive : 0 < U64.max := by simp [U64.max, U64.numBits]
  rcases armed with (zero | ⟨finite, _⟩) | idPending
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
  · have nonzero : s.host.ident4_wake.val ≠ 0 := by omega
    unfold identificationWake at identBound
    rw [ite_eq_right nonzero] at identBound
    omega

/-- What `wake` answers: the earliest of the first end of a static route and the clocks with nothing owed;
with a message owed and no retry, 0 unless the layer below deferred it at a
clock IP's time has not passed, and then the earliest of the first end of a static route,
the time after the deferral and the clocks; and never after the clocks. -/
structure IpWakeRun (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (w : U64) : Prop where
  quiet : s.host.icmp.len.val = 0 →
    w.val = min (routeEnd mem s.host) (min (identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val))
  owed : s.host.icmp.len.val ≠ 0 → s.retry = none → ¬ DeferredLive s → w.val = 0
  deferred : s.host.icmp.len.val ≠ 0 → s.retry = none → DeferredLive s →
    w.val = min (routeEnd mem s.host) (min (min (min (deferredNext s) s.reasm.earliest.val) s.host.want_wake.val)
      (identificationWake s.host.ident4_wake))
  bounded : w.val ≤
    min (identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val)

/-- `wake` of a state whose owed queue can be read (as `IpInv` says it can):
it answers, as `IpWakeRun` says, for any retry. -/
theorem ip_wake_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (routes : RoutesReadable mem s.host)
    (readable : ∃ front, icmp.Icmp.front mem s.host.icmp = ok front) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧ IpWakeRun mem s w := by
  obtain ⟨timers, run, bound⟩ := timers_readable mem s readable
  obtain ⟨w, ran, value⟩ := wake_of_timers mem s routes run
  refine ⟨w, ran, fun empty => ?_, fun owed none => ?_, fun owed none => ?_, by omega⟩
  · obtain ⟨_, run', exact_⟩ := timers_quiet mem s empty
    rw [run, Result.ok.injEq] at run'
    subst run'
    omega
  · obtain ⟨_, run', zero, -⟩ := timers_of_none mem s none
    rw [run, Result.ok.injEq] at run'
    subst run'
    intro idle
    have := zero owed idle
    omega
  · obtain ⟨_, run', -, exact_⟩ := timers_of_none mem s none
    rw [run, Result.ok.injEq] at run'
    subst run'
    intro live
    have := exact_ owed live
    omega

/-- `wake`'s answer is never after the reassemblies' wake-up. -/
theorem IpWakeRun.le_earliest {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : U64} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (r : IpWakeRun mem s w) : w.val ≤ s.reasm.earliest.val :=
  r.bounded.trans ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _))

/-- `Ip.wake`'s answer is never after `Reassembly.wake`'s. -/
theorem IpWakeRun.le_reassembly_wake {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w due : U64} (r : IpWakeRun mem s w)
    (asked : reasm.Reassembly.wake mem s.reasm = ok due) : w.val ≤ due.val :=
  Library.ok_inj asked ▸ r.le_earliest

/-- While a message is deferred with no retry, `wake` is never after the next
time and never `u64::MAX`. -/
theorem IpWakeRun.deferred_le {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : U64} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (r : IpWakeRun mem s w) (hz : s.host.icmp.len.val ≠ 0) (none : s.retry = none)
    (hl : DeferredLive s) :
    w.val ≤ deferredNext s ∧ w.val < U64.max := by
  have hpos : 0 < U64.max := by simp [U64.max, U64.numBits]
  rw [r.deferred hz none hl]
  unfold deferredNext; split_ifs <;> omega

theorem IpWakeRun.finite_of_armed {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : U64} {eff : Nat}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (r : IpWakeRun mem s w) (armed : RetryArmed s.host eff) : w.val ≠ U64.max := by
  have positive : 0 < U64.max := by simp [U64.max, U64.numBits]
  have bound := r.bounded
  rcases armed with (zero | ⟨finite, _⟩) | idPending
  · rw [zero] at bound; change w.val ≤ min _ (min 0 _) at bound; omega
  · have hle : s.host.want_wake.val ≤ U64.max := by scalar_tac
    have hne : s.host.want_wake.val ≠ U64.max := by
      intro eq
      apply finite
      apply UScalar.eq_of_val_eq
      have maxVal : core.num.U64.MAX.val = U64.max := by
        simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
      rwa [maxVal]
    omega
  · have nonzero : s.host.ident4_wake.val ≠ 0 := by omega
    unfold identificationWake at bound
    rw [ite_eq_right nonzero] at bound
    omega

/-- `Ip.want` writes the two wakeups of the host and nothing else. -/
theorem want_only_updates_wakes (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {tick : U64} {req : fictionet_interface_datagrams.IpSend U32 Unit}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      mem s tick req = ok s') :
    ∃ ww iw, s' = { s with host := { s.host with want_wake := ww, ident4_wake := iw } } := by
  have hFallback : ∀ (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (eff : U64),
      (∃ iw, h = { s.host with ident4_wake := iw }) →
      (do
        let i3 ← core.num.U64.MAX - 1000#u64
        if eff < i3 then do
          let i4 ← eff + 1000#u64
          ok { s with host := { h with want_wake := i4 } }
        else ok { s with host := { h with want_wake := 0#u64 } }) = ok s' →
      ∃ ww iw, s' = { s with host := { s.host with want_wake := ww, ident4_wake := iw } } := by
    rintro h eff ⟨iw, rfl⟩ hRun
    obtain ⟨cut, _, hRun⟩ := Library.bind_ok_inv hRun
    by_cases hLt : eff < cut
    · simp only [hLt, ↓reduceIte] at hRun
      obtain ⟨w, _, hEq⟩ := Library.bind_ok_inv hRun
      exact ⟨w, iw, (Library.ok_inj hEq).symm⟩
    · simp only [hLt, ↓reduceIte] at hRun
      exact ⟨0#u64, iw, (Library.ok_inj hRun).symm⟩
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
    at ran
  obtain ⟨now1, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨ans, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨b, _, ran⟩ := Library.bind_ok_inv ran
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    exact ⟨s.host.want_wake, s.host.ident4_wake, (Library.ok_inj ran).symm⟩
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨eff, _, ran⟩ := Library.bind_ok_inv ran
    cases hSrc : req.source with
    | V6 _ =>
      simp only [hSrc] at ran
      exact hFallback s.host eff ⟨s.host.ident4_wake, rfl⟩ ran
    | V4 _ =>
      simp only [hSrc] at ran
      cases hDst : req.destination with
      | V6 _ =>
        simp only [hDst] at ran
        exact hFallback s.host eff ⟨s.host.ident4_wake, rfl⟩ ran
      | V4 _ =>
        simp only [hDst] at ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨o, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨⟨c, p, i2⟩, hTriple, ran⟩ := Library.bind_ok_inv ran
        have hCP : c = s.host.config ∧ p = s.host.path_mtu_entries := by
          cases o with
          | none =>
            obtain ⟨hc, hpi⟩ := Prod.mk.inj (Library.ok_inj hTriple)
            exact ⟨hc.symm, (Prod.mk.inj hpi).1.symm⟩
          | some wake =>
            rcases hPmtu : s.host.path_mtu_entries with ⟨count, count6⟩
            simp only [hPmtu] at hTriple
            obtain ⟨b1, _, hTriple⟩ := Library.bind_ok_inv hTriple
            obtain ⟨⟨c1, wake1⟩, hC1, hTriple⟩ := Library.bind_ok_inv hTriple
            obtain ⟨i3, _, hEq⟩ := Library.bind_ok_inv hTriple
            obtain ⟨hc, hpi⟩ := Prod.mk.inj (Library.ok_inj hEq)
            have hp : (count, count6) = p := (Prod.mk.inj hpi).1
            have hC1Eq : c1 = s.host.config := by
              cases b1 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hC1
                exact (Prod.mk.inj (Library.ok_inj hC1)).1.symm
              | true =>
                simp only [↓reduceIte] at hC1
                by_cases hCnt : (count != 0#usize) = true
                · simp only [hCnt, ↓reduceIte] at hC1
                  obtain ⟨_, _, hC1⟩ := Library.bind_ok_inv hC1; obtain ⟨_, _, hC1⟩ := Library.bind_ok_inv hC1
                  obtain ⟨_, _, hC1⟩ := Library.bind_ok_inv hC1; obtain ⟨_, _, hC1⟩ := Library.bind_ok_inv hC1
                  obtain ⟨_, _, hC1⟩ := Library.bind_ok_inv hC1; obtain ⟨_, _, hC1⟩ := Library.bind_ok_inv hC1
                  exact (Prod.mk.inj (Library.ok_inj hC1)).1.symm
                · simp only [hCnt] at hC1; exact (Prod.mk.inj (Library.ok_inj hC1)).1.symm
            exact ⟨hc.symm.trans hC1Eq, hp.symm⟩
        obtain ⟨rfl, rfl⟩ := hCP
        by_cases hEff : eff < i2
        · simp only [uncurry_apply_pair, hEff, ↓reduceIte] at ran
          exact ⟨s.host.want_wake, i2, (Library.ok_inj ran).symm⟩
        · simp only [uncurry_apply_pair, hEff, ↓reduceIte] at ran
          exact hFallback { s.host with ident4_wake := i2 } eff ⟨i2, rfl⟩ ran

end IpEffect
