import FictionetLayerTcp.Groups.output_Conn_fits
import Library
import TcpLayer.Effect.Output.FinUnsent
import FictionetLayerTcp.Groups.output_Conn_plan_new_text

/-! # `Conn::plan_new_text`, the one place proofs read it

`plan_new_text` plans a segment or idle outcome after `text` bytes of new payload
have been chosen from `unsent` bytes:
- When `text > 0` or `fin_goes self text unsent` holds, it emits a segment at
  `send.next` with `text` bytes and `ACK | PSH` (when `text > 0`) or `ACK`, plus
  `FIN` when `fin_goes` is true.
- Otherwise, when the persist timer is reached, `send.max = send.una`, and
  `fits` lets octets go, it emits them at `send.next` with `ACK | PSH` (the
  override timeout).
- Otherwise, when `keep_alive_owed` is `Owed`, `send.max = send.una`, and no
  ACK is owed, it emits a keep-alive probe at `send.next - 1` with `0` bytes
  and `ACK`.
- Otherwise, it calls `plan_ack`, emitting its segment if any, or `Held` when
  `unsent > 0` and `Nothing` otherwise.

`plan_new_text_effect` states all outcomes as `PlanNewTextRun`. This is the only
file that unfolds `output.Conn.plan_new_text`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Segment flags emitted by `plan_new_text` when sending `text` bytes or a FIN. -/
def planNewTextFlags (unsent text : U64) (fg : Bool) : U8 :=
  let base := if (text > 0#u64) && (text >= unsent) then arrive.ACK ||| arrive.PSH else arrive.ACK
  if fg then base ||| arrive.FIN else base

/-- Guard for sending held text when the persist timer has run out in `plan_new_text`. -/
def planNewTextPersistGuard (self : conn.Conn B E) (persistReached : Bool) : Bool :=
  persistReached && decide (self.incarnation.send.max = self.incarnation.send.una)

/-- The persist timer's text does not go: its guard fails, or nothing fits. -/
def PlanNewTextNoPersist (self : conn.Conn B E) (unsent : U64) (persistReached : Bool) : Prop :=
  planNewTextPersistGuard self persistReached = false ∨
    output.Conn.fits iR iM eR eM self unsent self.incarnation.agreed.send_mss = ok 0#u64

/-- Guard for emitting a keep-alive probe in `plan_new_text`. -/
def planNewTextKeepAliveGuard (self : conn.Conn B E) : Bool :=
  ((match self.incarnation.keep_alive_owed with | .No => false | .Owed => true) &&
    decide (self.incarnation.send.max = self.incarnation.send.una)) &&
    !self.incarnation.ack_owed

/-- What a run of `plan_new_text` answers. -/
inductive PlanNewTextRun (self : conn.Conn B E) (unsent text : U64) : output.Planned → Prop
  /-- Either `text > 0` or `fin_goes` holds: emit a segment at `send.next`. -/
  | segment {fg : Bool}
      (fin_ok : output.Conn.fin_goes iR iM eR eM self text unsent = ok fg)
      (send_seg : (decide (text > 0#u64) || fg) = true) :
      PlanNewTextRun self unsent text (.Segment
        { seq := self.incarnation.send.next, text := text, flags := planNewTextFlags unsent text fg })
  /-- No text or FIN to send, the persist guard holds and `fits` octets fit: send them. -/
  | persist {fg persistReached : Bool} {fits : U64}
      (fin_ok : output.Conn.fin_goes iR iM eR eM self text unsent = ok fg)
      (no_seg : (decide (text > 0#u64) || fg) = false)
      (persist_ok : seq.reached self.incarnation.timers.persist self.now = ok persistReached)
      (persist_guard : planNewTextPersistGuard self persistReached = true)
      (fits_ok : output.Conn.fits iR iM eR eM self unsent self.incarnation.agreed.send_mss =
        ok fits)
      (fits_pos : fits > 0#u64) :
      PlanNewTextRun self unsent text (.Segment
        { seq := self.incarnation.send.next, text := fits, flags := arrive.ACK ||| arrive.PSH })
  /-- No text, FIN, or persist text, and the keep-alive guard holds: emit a keep-alive probe. -/
  | keep_alive {fg persistReached : Bool} {kaSeq : U64}
      (fin_ok : output.Conn.fin_goes iR iM eR eM self text unsent = ok fg)
      (no_seg : (decide (text > 0#u64) || fg) = false)
      (persist_ok : seq.reached self.incarnation.timers.persist self.now = ok persistReached)
      (no_persist : PlanNewTextNoPersist iR iM eR eM self unsent persistReached)
      (ka_guard : planNewTextKeepAliveGuard self = true)
      (ka_seq : self.incarnation.send.next - 1#u64 = ok kaSeq) :
      PlanNewTextRun self unsent text (.Segment
        { seq := kaSeq, text := 0#u64, flags := arrive.ACK })
  /-- Otherwise, `plan_ack` plans a bare ACK segment. -/
  | ack {fg persistReached : Bool} {p : output.Plan}
      (fin_ok : output.Conn.fin_goes iR iM eR eM self text unsent = ok fg)
      (no_seg : (decide (text > 0#u64) || fg) = false)
      (persist_ok : seq.reached self.incarnation.timers.persist self.now = ok persistReached)
      (no_persist : PlanNewTextNoPersist iR iM eR eM self unsent persistReached)
      (no_ka : planNewTextKeepAliveGuard self = false)
      (ack_ok : output.Conn.plan_ack iR iM eR eM self = ok (some p)) :
      PlanNewTextRun self unsent text (.Segment p)
  /-- Otherwise, `plan_ack` plans nothing: answer `Held` if text or the FIN waits, else `Nothing`. -/
  | no_ack {fg persistReached : Bool}
      (fin_ok : output.Conn.fin_goes iR iM eR eM self text unsent = ok fg)
      (no_seg : (decide (text > 0#u64) || fg) = false)
      (persist_ok : seq.reached self.incarnation.timers.persist self.now = ok persistReached)
      (no_persist : PlanNewTextNoPersist iR iM eR eM self unsent persistReached)
      (no_ka : planNewTextKeepAliveGuard self = false)
      (ack_none : output.Conn.plan_ack iR iM eR eM self = ok none) :
      PlanNewTextRun self unsent text (if waitsWith self unsent then .Held else .Nothing)

/-- `PlanNewTextRun` is deterministic. -/
theorem PlanNewTextRun.det {self : conn.Conn B E} {unsent text : U64}
    {r1 r2 : output.Planned}
    (h1 : PlanNewTextRun iR iM eR eM self unsent text r1)
    (h2 : PlanNewTextRun iR iM eR eM self unsent text r2) : r1 = r2 := by
  match h1, h2 with
  | .segment (fin_ok := hf1) .., .segment (fin_ok := hf2) .. =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2; rfl
  | .segment (fin_ok := hf1) (send_seg := hs),
    .persist (fin_ok := hf2) (no_seg := hns) ..
  | .segment (fin_ok := hf1) (send_seg := hs),
    .keep_alive (fin_ok := hf2) (no_seg := hns) ..
  | .segment (fin_ok := hf1) (send_seg := hs),
    .ack (fin_ok := hf2) (no_seg := hns) ..
  | .segment (fin_ok := hf1) (send_seg := hs),
    .no_ack (fin_ok := hf2) (no_seg := hns) ..
  | .persist (fin_ok := hf2) (no_seg := hns) ..,
    .segment (fin_ok := hf1) (send_seg := hs)
  | .keep_alive (fin_ok := hf2) (no_seg := hns) ..,
    .segment (fin_ok := hf1) (send_seg := hs)
  | .ack (fin_ok := hf2) (no_seg := hns) ..,
    .segment (fin_ok := hf1) (send_seg := hs)
  | .no_ack (fin_ok := hf2) (no_seg := hns) ..,
    .segment (fin_ok := hf1) (send_seg := hs) =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2; rw [hs] at hns; cases hns
  | .persist (fits_ok := hf1) .., .persist (fits_ok := hf2) .. =>
    rw [hf1, Result.ok.injEq] at hf2; subst hf2; rfl
  | .persist (persist_ok := hp1) (persist_guard := hg) (fits_ok := hf) (fits_pos := hpos) ..,
    .keep_alive (persist_ok := hp2) (no_persist := hnp) ..
  | .persist (persist_ok := hp1) (persist_guard := hg) (fits_ok := hf) (fits_pos := hpos) ..,
    .ack (persist_ok := hp2) (no_persist := hnp) ..
  | .persist (persist_ok := hp1) (persist_guard := hg) (fits_ok := hf) (fits_pos := hpos) ..,
    .no_ack (persist_ok := hp2) (no_persist := hnp) ..
  | .keep_alive (persist_ok := hp2) (no_persist := hnp) ..,
    .persist (persist_ok := hp1) (persist_guard := hg) (fits_ok := hf) (fits_pos := hpos) ..
  | .ack (persist_ok := hp2) (no_persist := hnp) ..,
    .persist (persist_ok := hp1) (persist_guard := hg) (fits_ok := hf) (fits_pos := hpos) ..
  | .no_ack (persist_ok := hp2) (no_persist := hnp) ..,
    .persist (persist_ok := hp1) (persist_guard := hg) (fits_ok := hf) (fits_pos := hpos) .. =>
    rw [hp1, Result.ok.injEq] at hp2; subst hp2
    rcases hnp with hnp | hnp
    · rw [hg] at hnp; cases hnp
    · rw [hf, Result.ok.injEq] at hnp; subst hnp; simp at hpos
  | .keep_alive (ka_seq := hk1) .., .keep_alive (ka_seq := hk2) .. =>
    rw [hk1, Result.ok.injEq] at hk2; subst hk2; rfl
  | .keep_alive (ka_guard := hg) .., .ack (no_ka := hnk) ..
  | .keep_alive (ka_guard := hg) .., .no_ack (no_ka := hnk) ..
  | .ack (no_ka := hnk) .., .keep_alive (ka_guard := hg) ..
  | .no_ack (no_ka := hnk) .., .keep_alive (ka_guard := hg) .. =>
    rw [hg] at hnk; cases hnk
  | .ack (ack_ok := ha1) .., .ack (ack_ok := ha2) .. =>
    rw [ha1, Result.ok.injEq, Option.some.injEq] at ha2; subst ha2; rfl
  | .ack (ack_ok := ha1) .., .no_ack (ack_none := ha2) ..
  | .no_ack (ack_none := ha2) .., .ack (ack_ok := ha1) .. =>
    rw [ha1, Result.ok.injEq] at ha2; cases ha2
  | .no_ack .., .no_ack .. => rfl

private theorem segmentFlags_eq (unsent text : U64) :
    (if (text > 0#u64) && (text >= unsent) then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) =
      ok (if (text > 0#u64) && (text >= unsent) then arrive.ACK ||| arrive.PSH else arrive.ACK) := by
  split <;> rfl

private theorem persistGuard_eq (self : conn.Conn B E) (persistReached : Bool) :
    (persistReached && (self.incarnation.send.max = self.incarnation.send.una)) =
      planNewTextPersistGuard self persistReached := rfl

private def keepAliveBool : conn.KeepAlive → Bool
  | .No => false
  | .Owed => true

private theorem keepAliveGuard_of_bool (self : conn.Conn B E) :
    (((keepAliveBool self.incarnation.keep_alive_owed &&
      (self.incarnation.send.max = self.incarnation.send.una)) &&
      (¬ self.incarnation.ack_owed)) = planNewTextKeepAliveGuard self) := by
  unfold planNewTextKeepAliveGuard keepAliveBool
  cases self.incarnation.keep_alive_owed <;> cases self.incarnation.ack_owed <;> rfl

theorem plan_new_text_to_run {self : conn.Conn B E} {unsent text : U64} {out : output.Planned}
    (h : output.Conn.plan_new_text iR iM eR eM self unsent text = ok out) :
    PlanNewTextRun iR iM eR eM self unsent text out := by
  unfold output.Conn.plan_new_text at h
  obtain ⟨fg, hfg, h1⟩ := Library.bind_ok_inv h
  cases hseg : (decide (text > 0#u64) || fg) with
  | true =>
    simp only [hseg, ↓reduceIte] at h1
    rw [segmentFlags_eq, bind_ok] at h1
    cases fg with
    | true =>
      simp only [↓reduceIte, lift, bind_ok, Result.ok.injEq] at h1
      subst h1
      simpa [planNewTextFlags] using PlanNewTextRun.segment hfg hseg
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1
      subst h1
      simpa [planNewTextFlags] using PlanNewTextRun.segment hfg hseg
  | false =>
    simp only [hseg, Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨persistReached, hper, h2⟩ := Library.bind_ok_inv h1
    rw [persistGuard_eq] at h2
    cases hpg : planNewTextPersistGuard self persistReached
    on_goal 2 =>
      simp only [hpg, ↓reduceIte] at h2
      obtain ⟨fits, hfits, h2⟩ := Library.bind_ok_inv h2
      by_cases hf : fits > 0#u64
      on_goal 1 =>
        simp only [hf, ↓reduceIte, lift, bind_ok, Result.ok.injEq] at h2
        subst h2
        exact .persist hfg hseg hper hpg hfits hf
      have h0 : fits = 0#u64 := by scalar_tac
      subst h0
      have hnp : PlanNewTextNoPersist iR iM eR eM self unsent persistReached := Or.inr hfits
      simp only [hf, ↓reduceIte] at h2
    on_goal 1 =>
      have hnp : PlanNewTextNoPersist iR iM eR eM self unsent persistReached := Or.inl hpg
      simp only [hpg, Bool.false_eq_true, ↓reduceIte] at h2
    all_goals
        obtain ⟨b1, hb1, h2⟩ := Library.bind_ok_inv h2
        have hguard : ((b1 && (self.incarnation.send.max = self.incarnation.send.una)) &&
            (¬ self.incarnation.ack_owed)) = planNewTextKeepAliveGuard self := by
          unfold planNewTextKeepAliveGuard
          cases hkow : self.incarnation.keep_alive_owed <;>
            (rw [hkow] at hb1; have hb1' := Library.ok_inj hb1; rw [← hb1']
             cases self.incarnation.ack_owed <;> rfl)
        rw [hguard] at h2
        cases hka : planNewTextKeepAliveGuard self with
        | true =>
          simp only [hka, ↓reduceIte] at h2
          obtain ⟨kaSeq, hks, hret⟩ := Library.bind_ok_inv h2
          have hout := Library.ok_inj hret
          subst hout
          exact .keep_alive hfg hseg hper hnp hka hks
        | false =>
          simp only [hka, Bool.false_eq_true, ↓reduceIte] at h2
          obtain ⟨o, ho, hret⟩ := Library.bind_ok_inv h2
          cases o with
          | some p =>
            have hout := Library.ok_inj hret
            subst hout
            exact .ack hfg hseg hper hnp hka ho
          | none =>
            rw [held_or_nothing_eq, Result.ok.injEq] at hret
            subst hret
            exact .no_ack hfg hseg hper hnp hka ho

theorem plan_new_text_of_run {self : conn.Conn B E} {unsent text : U64} {out : output.Planned}
    (run : PlanNewTextRun iR iM eR eM self unsent text out) :
    output.Conn.plan_new_text iR iM eR eM self unsent text = ok out := by
  unfold output.Conn.plan_new_text
  match run with
  | .segment (fg := fg) (fin_ok := hfg) (send_seg := hseg) =>
    rw [hfg, bind_ok]
    simp only [hseg, ↓reduceIte]
    rw [segmentFlags_eq, bind_ok]
    cases fg <;> simp [planNewTextFlags, lift, bind_ok]
  | .persist (fits := fits) (fin_ok := hfg) (no_seg := hseg) (persist_ok := hper)
      (persist_guard := hpg) (fits_ok := hfits) (fits_pos := hf) =>
    rw [hfg, bind_ok]
    simp only [hseg, Bool.false_eq_true, ↓reduceIte]
    rw [hper, bind_ok, persistGuard_eq]
    simp only [hpg, ↓reduceIte]
    rw [hfits, bind_ok]
    simp only [lift, bind_ok, hf, ↓reduceIte]
  | .keep_alive (persistReached := persistReached) (fin_ok := hfg) (no_seg := hseg) (persist_ok := hper)
      (no_persist := hpg) (ka_guard := hka) (ka_seq := hks) =>
    rw [hfg, bind_ok]
    simp only [hseg, Bool.false_eq_true, ↓reduceIte]
    rw [hper, bind_ok, persistGuard_eq]
    cases hg : planNewTextPersistGuard self persistReached
    on_goal 2 =>
      have hfits0 := hpg.resolve_left (by rw [hg]; simp)
      simp only [↓reduceIte]
      rw [hfits0, bind_ok]
      simp only [gt_iff_lt, lt_self_iff_false, ↓reduceIte]
    on_goal 1 => simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      refine (congrArg (fun r => Aeneas.Std.bind r _)
        (?_ : _ = ok (keepAliveBool self.incarnation.keep_alive_owed))).trans ?_
      · cases self.incarnation.keep_alive_owed <;> rfl
      rw [bind_ok, keepAliveGuard_of_bool]
      simp only [hka, ↓reduceIte]
      rw [hks, bind_ok]
  | .ack (persistReached := persistReached) (fin_ok := hfg) (no_seg := hseg) (persist_ok := hper)
      (no_persist := hpg) (no_ka := hka) (ack_ok := ho) =>
    rw [hfg, bind_ok]
    simp only [hseg, Bool.false_eq_true, ↓reduceIte]
    rw [hper, bind_ok, persistGuard_eq]
    cases hg : planNewTextPersistGuard self persistReached
    on_goal 2 =>
      have hfits0 := hpg.resolve_left (by rw [hg]; simp)
      simp only [↓reduceIte]
      rw [hfits0, bind_ok]
      simp only [gt_iff_lt, lt_self_iff_false, ↓reduceIte]
    on_goal 1 => simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      refine (congrArg (fun r => Aeneas.Std.bind r _)
        (?_ : _ = ok (keepAliveBool self.incarnation.keep_alive_owed))).trans ?_
      · cases self.incarnation.keep_alive_owed <;> rfl
      rw [bind_ok, keepAliveGuard_of_bool]
      simp only [hka, Bool.false_eq_true, ↓reduceIte]
      rw [ho, bind_ok]
  | .no_ack (persistReached := persistReached) (fin_ok := hfg) (no_seg := hseg) (persist_ok := hper)
      (no_persist := hpg) (no_ka := hka) (ack_none := ho) =>
    rw [hfg, bind_ok]
    simp only [hseg, Bool.false_eq_true, ↓reduceIte]
    rw [hper, bind_ok, persistGuard_eq]
    cases hg : planNewTextPersistGuard self persistReached
    on_goal 2 =>
      have hfits0 := hpg.resolve_left (by rw [hg]; simp)
      simp only [↓reduceIte]
      rw [hfits0, bind_ok]
      simp only [gt_iff_lt, lt_self_iff_false, ↓reduceIte]
    on_goal 1 => simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      refine (congrArg (fun r => Aeneas.Std.bind r _)
        (?_ : _ = ok (keepAliveBool self.incarnation.keep_alive_owed))).trans ?_
      · cases self.incarnation.keep_alive_owed <;> rfl
      rw [bind_ok, keepAliveGuard_of_bool]
      simp only [hka, Bool.false_eq_true, ↓reduceIte]
      rw [ho, bind_ok]
      exact held_or_nothing_eq iR iM eR eM self unsent

/-- The effect lemma of `plan_new_text`, the only proof that unfolds it. -/
theorem plan_new_text_effect (self : conn.Conn B E) (unsent text : U64) (out : output.Planned) :
    output.Conn.plan_new_text iR iM eR eM self unsent text = ok out ↔
      PlanNewTextRun iR iM eR eM self unsent text out :=
  ⟨plan_new_text_to_run iR iM eR eM, plan_new_text_of_run iR iM eR eM⟩

end TcpEffect
