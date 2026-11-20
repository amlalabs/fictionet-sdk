import SshRefines.Kex

/-! # Byte accounting and the rekey rule

`rekey_due_spec`: the translated test is `SshSpec.rekeyDue` (RFC 4253
section 9, RFC 4251 section 9.3.2: a gigabyte, 2^28 packets or an hour under the
current keys).
`transmitted_refines`: the adapter's report of a stamped packet's wire size,
as a whole step. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

theorem rekey_due_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) :
    engine.Ssh.rekey_due bi wi ai s = ok (SshSpec.rekeyDue (view m c s)) := by
  have rb : engine.REKEY_BYTES.val = 1073741824 := by simp only [engine.REKEY_BYTES]; rfl
  have rm : engine.REKEY_MILLISECONDS.val = 3600000 := by
    simp only [engine.REKEY_MILLISECONDS]; rfl
  have rp : engine.REKEY_PACKETS.val = SshSpec.rekeyPackets := by
    simp only [engine.REKEY_PACKETS, SshSpec.rekeyPackets]; rfl
  unfold engine.Ssh.rekey_due SshSpec.rekeyDue
  cases hm : s.send_material with
  | none => simp [view, hm, core.option.Option.is_none]
  | some x =>
    simp only [core.option.Option.is_none, view, hm,
      Option.map_some, Option.isSome_some, Bool.true_and]
    by_cases ht : s.transmitted >= engine.REKEY_BYTES
    · have : 1073741824 ≤ s.transmitted.val := by
        have := (UScalar.le_equiv _ _).mp ht; omega
      simp [ht, this]
    · have : ¬ 1073741824 ≤ s.transmitted.val := by
        intro h; exact ht ((UScalar.le_equiv _ _).mpr (by omega))
      simp only [ht, ↓reduceIte, this, decide_false, Bool.false_or]
      by_cases hp : s.sent_under_keys >= engine.REKEY_PACKETS
      · have : SshSpec.rekeyPackets ≤ s.sent_under_keys.val := by
          have := (UScalar.le_equiv _ _).mp hp; omega
        simp [hp, this]
      have : ¬ SshSpec.rekeyPackets ≤ s.sent_under_keys.val := by
        intro h; exact hp ((UScalar.le_equiv _ _).mpr (by omega))
      simp only [hp, ↓reduceIte, this, decide_false, Bool.false_or]
      -- RFC 4344 section 3.1: more than 2^31 packets received under the keys.
      have lift_sub : lift (core.num.U32.wrapping_sub s.receive_sequence s.receive_keys_at) =
          ok (core.num.U32.wrapping_sub s.receive_sequence s.receive_keys_at) := rfl
      have sub : u32 s.receive_sequence - u32 s.receive_keys_at =
          u32 (core.num.U32.wrapping_sub s.receive_sequence s.receive_keys_at) := by
        unfold u32
        rw [core.num.U32.wrapping_sub_bv_eq, UInt32.ofBitVec_sub]
      have rr : engine.REKEY_RECEIVED.val = SshSpec.rekeyReceived.toNat := by
        simp only [engine.REKEY_RECEIVED, SshSpec.rekeyReceived]; rfl
      have recv : (core.num.U32.wrapping_sub s.receive_sequence s.receive_keys_at >
          engine.REKEY_RECEIVED) ↔ SshSpec.rekeyReceived <
            u32 (core.num.U32.wrapping_sub s.receive_sequence s.receive_keys_at) := by
        rw [UInt32.lt_iff_toNat_lt]
        have : (u32 (core.num.U32.wrapping_sub s.receive_sequence s.receive_keys_at)).toNat =
            (core.num.U32.wrapping_sub s.receive_sequence s.receive_keys_at).val := rfl
        rw [this, ← rr]
        exact UScalar.lt_equiv _ _
      simp only [lift_sub, bind_ok, sub]
      by_cases hq : core.num.U32.wrapping_sub s.receive_sequence s.receive_keys_at >
          engine.REKEY_RECEIVED
      · simp [hq, recv.mp hq]
      have hq' : ¬ SshSpec.rekeyReceived <
          u32 (core.num.U32.wrapping_sub s.receive_sequence s.receive_keys_at) :=
        fun h => hq (recv.mpr h)
      simp only [hq, ↓reduceIte, hq', decide_false, Bool.false_or]
      by_cases hn : s.now >= s.key_since
      · have hle : s.key_since.val ≤ s.now.val := (UScalar.le_equiv _ _).mp hn
        obtain ⟨d, hd, hdv⟩ := ok_of_spec (U64.sub_spec (x := s.now) (y := s.key_since) hle)
        simp only [hn, ↓reduceIte, hd, bind_ok]
        have : (d ≥ engine.REKEY_MILLISECONDS) ↔ 3600000 ≤ s.now.val - s.key_since.val := by
          rw [← hdv.1, ← rm]; exact UScalar.le_equiv _ _
        simp [this]
      · have hlt : s.now.val < s.key_since.val := by
          have : ¬ s.key_since.val ≤ s.now.val := fun h => hn ((UScalar.le_equiv _ _).mpr h)
          omega
        have z : s.now.val - s.key_since.val = 0 := by omega
        have : ¬ (0#u64 ≥ engine.REKEY_MILLISECONDS) := by
          intro h; have := (UScalar.le_equiv _ _).mp h; rw [rm] at this; simp at this
        simp [hn, z, rm]

/-- The machine-integer bridge of a report: the byte count stays below 2^64. -/
def ReportFits (a : SshSpec.State) (bytes : Nat) : Prop := a.transmitted + bytes < 2 ^ 64

/-- The step that takes a report: the connection is live and the report names the pending
stamp. Only then does the Rust add to the counter or begin a rekey. -/
def ReportTaken (a : SshSpec.State) (epoch : Nat) : Prop :=
  a.closed = false ∧ a.unaccounted = some epoch

/-- The machine limits of owner decision 1 are asked only on the branch that does the
arithmetic: `report` only for a taken report of the current send epoch (a report of an older
epoch, after NEWKEYS, adds nothing), `draw` only for a taken report (it may begin a rekey). A
closed connection or a report that does not match the pending stamp is refused for every
representable byte count. -/
theorem transmitted_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (epoch bytes : Std.U64)
    (draw : ReportTaken a epoch.val → DrawFits a)
    (report : ReportTaken a epoch.val → epoch.val = a.sendEpoch → ReportFits a bytes.val) :
    StepRefines bi wi ai m c (.Transmitted epoch bytes) (.transmitted epoch.val bytes.val) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  by_cases hc : s.closed
  · refine not_taken (by simp [step.Ssh.step, step.Ssh.on_transmitted, hc]) ?_
    rintro ⟨t, st⟩
    cases st
    simp_all [view]
  by_cases hu : s.unaccounted = some epoch
  swap
  · refine not_taken ?_ ?_
    rotate_left
    · rintro ⟨t, st⟩
      cases st
      rename_i pending
      apply hu
      cases h : s.unaccounted <;> simp_all [view]
    cases h : s.unaccounted with
    | none => simp [step.Ssh.step, step.Ssh.on_transmitted, hc, h, engine.holds_u64]
    | some x =>
      have : x ≠ epoch := fun e => hu (by rw [h, e])
      simp [step.Ssh.step, step.Ssh.on_transmitted, hc, h, engine.holds_u64, this]
  have tk : ReportTaken (view m c s) epoch.val := by simp [ReportTaken, view, hc, hu]
  have draw := draw tk
  -- The new count.
  have count : ∃ i : Std.U64,
      (if epoch = s.send_epoch then s.transmitted + bytes else ok s.transmitted) = ok i ∧
      i.val = if epoch.val = s.send_epoch.val then s.transmitted.val + bytes.val
        else s.transmitted.val := by
    by_cases he : epoch = s.send_epoch
    · have report := report tk (by simp [view, he])
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.transmitted) (y := bytes)
        (by unfold ReportFits at report; simp [view] at report; scalar_tac))
      exact ⟨i, by simp [he, hi], by simp [he, hiv]⟩
    · have : epoch.val ≠ s.send_epoch.val := fun e => he (UScalar.eq_of_val_eq e)
      exact ⟨s.transmitted, by simp [he], by simp [this]⟩
  obtain ⟨i, hi, hiv⟩ := count
  let s1 := { s with unaccounted := none, transmitted := i }
  have v1 : view m c s1 = (let t := { view m c s with unaccounted := none }
      if epoch.val = t.sendEpoch then { t with transmitted := t.transmitted + bytes.val } else t) := by
    by_cases he : epoch.val = s.send_epoch.val
    · simp [s1, view, he, hiv]
    · simp [s1, view, he, hiv]
  have wf1 : Wf s1 := { wf with caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl }
  have due := rekey_due_spec bi wi ai m c s1
  have step_eq : ∀ s', engine.Ssh.impl.transmitted bi wi ai s epoch bytes = ok s' →
      step.Ssh.step bi wi ai s (.Transmitted epoch bytes) = ok (some .None, s') := by
    intro s' h
    simp [step.Ssh.step, step.Ssh.on_transmitted, hc, hu, engine.holds_u64, h]
  have spec_step : SshSpec.EngineStep c (view m c s) (.transmitted epoch.val bytes.val)
      (SshSpec.transmitted c (view m c s) epoch.val bytes.val) :=
    SshSpec.EngineStep.transmitted _ _ _ (live_of hc) (by simp [view, hu])
  have finish : ∀ s', engine.Ssh.impl.transmitted bi wi ai s epoch bytes = ok s' → Wf s' →
      Keeps s s' → view m c s' = SshSpec.transmitted c (view m c s) epoch.val bytes.val →
      StepRefines bi wi ai m c (.Transmitted epoch bytes) (.transmitted epoch.val bytes.val) s
        (view m c s) := by
    intro s' h w k v
    refine taken (obs := .None) r (step_eq s' h) w k.settings k.world ?_
    rw [v]
    simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ _ _ valid spec_step
  have teq : SshSpec.transmitted c (view m c s) epoch.val bytes.val =
      (if SshSpec.rekeyDue (view m c s1) && (view m c s1).exchange.isNone then
        SshSpec.beginExchange c (view m c s1) else view m c s1) := by
    rw [v1]; rfl
  by_cases hd : SshSpec.rekeyDue (view m c s1) = true ∧ s.exchange = none
  · have draw1 : DrawFits (view m c s1) := by simpa [DrawFits, s1, view] using draw
    obtain ⟨s', hb, w', k, v⟩ := begin_exchange_spec bi wi ai m c s1 wf1 laws draw1
      (by have := r.kexRoom (by simp [view]; exact hd.2); simpa [s1] using this)
    have hx : (view m c s1).exchange = none := by simp [s1, view, hd.2]
    apply finish s' ?_ w' ⟨k.settings, k.world⟩
    · rw [v, teq]; simp [hd.1, hx]
    · simp only [engine.Ssh.impl.transmitted, hi, bind_ok]
      rw [show ({ s with unaccounted := none, transmitted := i } : engine.Ssh B W A N M) = s1 from rfl, due]
      simp [hd.1, hd.2, core.option.Option.is_none, hb]
  · have nd : ¬ (SshSpec.rekeyDue (view m c s1) = true ∧ (view m c s1).exchange = none) := by
      intro h; exact hd ⟨h.1, by simpa [s1, view] using h.2⟩
    apply finish s1 ?_ wf1 ⟨rfl, rfl⟩
    · rw [teq]
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
      rw [ite_eq_right_of_eq_false _ _ (eq_false nd)]
    · simp only [engine.Ssh.impl.transmitted, hi, bind_ok]
      rw [show ({ s with unaccounted := none, transmitted := i } : engine.Ssh B W A N M) = s1 from rfl, due]
      by_cases hr : SshSpec.rekeyDue (view m c s1) = true
      · have hx : s.exchange ≠ none := fun e => hd ⟨hr, e⟩
        cases hxs : s.exchange with
        | none => exact absurd hxs hx
        | some x => simp [hr, core.option.Option.is_none]
      · simp [hr]

/-- A report on a closed connection, or one that does not name the pending stamp, refines
for every representable byte count and draw counter, with no machine limit. -/
theorem transmitted_refines_unmatched (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (epoch bytes : Std.U64)
    (h : ¬ ReportTaken a epoch.val) :
    StepRefines bi wi ai m c (.Transmitted epoch bytes) (.transmitted epoch.val bytes.val) s a :=
  transmitted_refines bi wi ai m c valid s a r laws epoch bytes (fun t => absurd t h)
    (fun t _ => absurd t h)

end SshRefines
