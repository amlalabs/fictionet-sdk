import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_wake
import Library

/-! # `Ip::wake` (with `Ip::wake_deferred`), the one place proofs read it

`wake` answers 0 while a message is owed and not deferred at a clock IP's
time has not passed; while one is owed and so deferred, the earliest of the
next time after the deferral (stopping at `u64::MAX - 1`), the reassemblies'
wake-up and the wake-up a send asked for; with nothing owed, the earlier of
the last two. `ip_wake_effect` states it; it is the only proof that unfolds
`wake` or `wake_deferred`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The layer below deferred the front message at a clock IP's time has not
passed: `deferred_at` is set and not before `host.now`. -/
def DeferredLive (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  s.deferred_at.val ≠ U64.max ∧ s.host.now.val ≤ s.deferred_at.val

/-- The time after the deferral, stopping at `u64::MAX - 1`. -/
def deferredNext (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  if s.deferred_at.val < U64.max - 1 then s.deferred_at.val + 1 else U64.max - 1

/-- What `wake` answers, in its three cases. -/
structure IpWakeRun (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (w : U64) : Prop where
  quiet : s.host.icmp.len.val = 0 → w.val = min s.host.want_wake.val s.reasm.earliest.val
  owed : s.host.icmp.len.val ≠ 0 → ¬ DeferredLive s → w.val = 0
  deferred : s.host.icmp.len.val ≠ 0 → DeferredLive s →
    w.val = min (min (deferredNext s) s.reasm.earliest.val) s.host.want_wake.val

theorem ip_wake_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w ∧
      IpWakeRun s w := by
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have hrw : reasm.Reassembly.wake mem s.reasm = ok s.reasm.earliest := rfl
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
      let w : U64 := if s.host.want_wake < a1 then s.host.want_wake else a1
      refine ⟨w, by dsimp only [w]; split_ifs <;> rfl, fun h => absurd h hne,
        fun _ h => absurd hlive h, fun _ _ => ?_⟩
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
    let w : U64 := if s.host.want_wake < s.reasm.earliest then s.host.want_wake else s.reasm.earliest
    refine ⟨w, by dsimp only [w]; split_ifs <;> rfl, fun _ => ?_, fun h => absurd hz h,
      fun h => absurd hz h⟩
    dsimp only [w]; split_ifs <;> scalar_tac

/-- `wake`'s answer is never after the reassemblies' wake-up. -/
theorem IpWakeRun.le_earliest {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : U64}
    (r : IpWakeRun s w) : w.val ≤ s.reasm.earliest.val := by
  by_cases hz : s.host.icmp.len.val = 0
  · rw [r.quiet hz]; exact Nat.min_le_right _ _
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

end IpEffect
