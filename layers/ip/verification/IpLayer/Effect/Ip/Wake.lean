import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_wake
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_want
import CallTime
import Library

/-! # `Ip::wake` (with `Ip::wake_deferred`), the one place proofs read it

`wake` answers 0 while a message is owed and not deferred at a clock IP's
time has not passed; while one is owed and so deferred, the earliest of the
next time after the deferral (stopping at `u64::MAX - 1`), the reassemblies'
wake-up and the deadlines for a send or an IPv4 ID; with nothing owed, the
earliest of those deadlines. `ip_wake_effect` states it and is the only proof that unfolds
`wake` or `wake_deferred`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A retry requested by `want` survives preparation at the same call clock. -/
def RetryArmed (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (eff : Nat) : Prop :=
  (h.want_wake = 0#u64 ∨ (h.want_wake ≠ core.num.U64.MAX ∧ eff < h.want_wake.val)) ∨
    eff < h.ident4_wake.val

theorem want_later_armed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (later : Host.header_for mem s.host rq = ok .Later)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s') :
    RetryArmed s'.host (max (Machines.callNow now).val s.host.now.val) := by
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
      RetryArmed s'.host eff.val := by
    intro h run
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
      refine Or.inl (Or.inr ⟨?_, by dsimp; omega⟩)
      intro eq
      change wake = core.num.U64.MAX at eq
      rw [eq, maxVal] at woke
      have earlyVal : eff.val < threshold.val := early
      omega
    · rw [Result.ok.injEq] at run
      rw [← run]
      exact Or.inl (Or.inl rfl)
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
        exact Or.inr laterId
      · exact fallback { s.host with config := c, path_mtu_entries := p, ident4_wake := t } ran
    · exact fallback s.host ran
  · exact fallback s.host ran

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

/-- What `wake` answers, in its three cases. -/
structure IpWakeRun (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (w : U64) : Prop where
  quiet : s.host.icmp.len.val = 0 →
    w.val = min (identificationWake s.host.ident4_wake) (min s.host.want_wake.val s.reasm.earliest.val)
  owed : s.host.icmp.len.val ≠ 0 → ¬ DeferredLive s → w.val = 0
  deferred : s.host.icmp.len.val ≠ 0 → DeferredLive s →
    w.val = min (min (min (deferredNext s) s.reasm.earliest.val) s.host.want_wake.val)
      (identificationWake s.host.ident4_wake)

theorem ip_wake_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      IpWakeRun s w := by
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have hrw : reasm.Reassembly.wake mem s.reasm = ok s.reasm.earliest := rfl
  obtain ⟨ident, identRun, identVal⟩ := identification_wake_effect mem s.host
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
  by_cases hgt : s.host.icmp.len > 0#usize
  · have hne : s.host.icmp.len.val ≠ 0 := by scalar_tac
    simp only [hgt, ↓reduceIte]
    by_cases hlive : DeferredLive s
    · have hd1 : ¬ s.deferred_at = core.num.U64.MAX := by
        intro h; apply hlive.1; rw [h, hmax64]
      have hd2 : ¬ s.deferred_at < s.host.now := by
        have := hlive.2; scalar_tac
      simp only [hd1, hd2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      unfold Ip.wake_deferred
      obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
        (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by scalar_tac))
      have hiv' : i.val = U64.max - 1 := by
        have h1 : (1#u64 : U64).val = 1 := rfl
        rw [hiv.1, hmax64, h1]
      rw [hi, bind_ok]
      have hat : ∃ a : U64, (if s.deferred_at < i then s.deferred_at + 1#u64 else ok i) = ok a ∧
          a.val = deferredNext s := by
        by_cases hlt : s.deferred_at < i
        · obtain ⟨a, ha, hav⟩ := Library.ok_of_spec
            (U64.add_spec (x := s.deferred_at) (y := 1#u64) (by scalar_tac))
          refine ⟨a, by simp [hlt, ha], ?_⟩
          have h1 : (1#u64 : U64).val = 1 := rfl
          have : s.deferred_at.val < U64.max - 1 := by scalar_tac
          simp only [deferredNext, this, ↓reduceIte]; rw [hav, h1]
        · refine ⟨i, by simp [hlt], ?_⟩
          have : ¬ s.deferred_at.val < U64.max - 1 := by scalar_tac
          simp only [deferredNext, this, ↓reduceIte]; exact hiv'
      obtain ⟨a, ha, hav⟩ := hat
      rw [ha, bind_ok, hrw, bind_ok]
      let a1 : U64 := if s.reasm.earliest < a then s.reasm.earliest else a
      have ha1 : (if s.reasm.earliest < a then ok s.reasm.earliest else ok a) = (ok a1 : Result U64) := by
        dsimp only [a1]; split_ifs <;> rfl
      have ha1v : a1.val = min (deferredNext s) s.reasm.earliest.val := by
        dsimp only [a1]; split_ifs <;> scalar_tac
      rw [ha1, bind_ok]
      let want : U64 := if s.host.want_wake < a1 then s.host.want_wake else a1
      have wantRun : (if s.host.want_wake < a1 then ok s.host.want_wake else ok a1) =
          (ok want : Result U64) := by dsimp only [want]; split_ifs <;> rfl
      have wantVal : want.val = min a1.val s.host.want_wake.val := by
        dsimp only [want]; split_ifs <;> scalar_tac
      rw [wantRun, bind_ok, identRun, bind_ok]
      let w : U64 := if ident < want then ident else want
      refine ⟨w, by dsimp only [w]; split_ifs <;> rfl, fun h => absurd h hne,
        fun _ h => absurd hlive h, fun _ _ => ?_⟩
      rw [← ha1v, ← wantVal, ← identVal]
      dsimp only [w]; split_ifs <;> scalar_tac
    · have hd : (s.deferred_at = core.num.U64.MAX ∨ s.deferred_at < s.host.now) := by
        by_contra hc
        apply hlive
        refine ⟨fun h => hc (Or.inl (UScalar.eq_of_val_eq (by rw [h, hmax64]))), ?_⟩
        have : ¬ s.deferred_at < s.host.now := fun h => hc (Or.inr h)
        scalar_tac
      have hb : ((s.deferred_at = core.num.U64.MAX) || (s.deferred_at < s.host.now)) = true := by
        simpa using hd
      simp only [hb, ↓reduceIte]
      exact ⟨0#u64, rfl, fun h => absurd h hne, fun _ _ => rfl, fun _ h => absurd h hlive⟩
  · have hz : s.host.icmp.len.val = 0 := by scalar_tac
    simp only [hgt, ↓reduceIte, hrw, bind_ok]
    let want : U64 := if s.host.want_wake < s.reasm.earliest then s.host.want_wake else s.reasm.earliest
    have wantRun : (if s.host.want_wake < s.reasm.earliest then ok s.host.want_wake else ok s.reasm.earliest) =
        (ok want : Result U64) := by dsimp only [want]; split_ifs <;> rfl
    have wantVal : want.val = min s.host.want_wake.val s.reasm.earliest.val := by
      dsimp only [want]; split_ifs <;> scalar_tac
    rw [wantRun, bind_ok, identRun, bind_ok]
    let w : U64 := if ident < want then ident else want
    refine ⟨w, by dsimp only [w]; split_ifs <;> rfl, fun _ => ?_, fun h => absurd hz h,
      fun h => absurd hz h⟩
    rw [← wantVal, ← identVal]
    dsimp only [w]; split_ifs <;> scalar_tac

/-- `wake`'s answer is never after the reassemblies' wake-up. -/
theorem IpWakeRun.le_earliest {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : U64}
    (r : IpWakeRun s w) : w.val ≤ s.reasm.earliest.val := by
  by_cases hz : s.host.icmp.len.val = 0
  · rw [r.quiet hz]; exact (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
  · by_cases hl : DeferredLive s
    · rw [r.deferred hz hl]; omega
    · rw [r.owed hz hl]; exact Nat.zero_le _

/-- While a message is deferred, `wake` is never after the next time and never
`u64::MAX`. -/
theorem IpWakeRun.deferred_le {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : U64}
    (r : IpWakeRun s w) (hz : s.host.icmp.len.val ≠ 0) (hl : DeferredLive s) :
    w.val ≤ deferredNext s ∧ w.val < U64.max := by
  have hpos : 0 < U64.max := by simp [U64.max, U64.numBits]
  rw [r.deferred hz hl]
  unfold deferredNext; split_ifs <;> omega

theorem IpWakeRun.finite_of_armed {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : U64} {eff : Nat}
    (r : IpWakeRun s w) (armed : RetryArmed s.host eff) : w.val ≠ U64.max := by
  have positive : 0 < U64.max := by simp [U64.max, U64.numBits]
  by_cases empty : s.host.icmp.len.val = 0
  · rw [r.quiet empty]
    rcases armed with (zero | ⟨finite, _⟩) | idPending
    · rw [zero]; change min _ (min 0 _) ≠ U64.max; omega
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
      unfold identificationWake
      rw [ite_eq_right nonzero]
      omega
  · by_cases pending : DeferredLive s
    · exact Nat.ne_of_lt (r.deferred_le empty pending).2
    · rw [r.owed empty pending]; omega

end IpEffect
