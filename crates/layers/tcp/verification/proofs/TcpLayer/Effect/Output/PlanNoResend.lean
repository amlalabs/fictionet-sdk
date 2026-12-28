import FictionetLayerTcp.Groups.output_segment_or_nothing
import TcpLayer.Effect.Conn.Constants
import Library
import FictionetLayerTcp.Groups.output_Conn_plan_no_resend

/-! # `Conn::plan_no_resend`, the one place proofs read it

`plan_no_resend` reads `unsent`. If `unsent = 0`, `send.fin = .None`, and
`keep_alive_owed = .No`, it emits what `plan_ack` + `segment_or_nothing` give.
Otherwise, if any cold-start bit (`COLD_TX`, `COLD_IW`, `COLD_LIMITED`) is set
it delegates to `plan_new_cold`; else it bounds new text with `sendable_unsent`
when `unsent > 0` (or `0` when `unsent = 0`) and delegates to `plan_new_text`.

`plan_no_resend_effect` states all outcomes as `PlanNoResendRun`. This is the only file
that unfolds `output.Conn.plan_no_resend`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv ok_inj)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The cold-state mask tested by `plan_no_resend`. -/
abbrev planNewColdMask : U8 :=
  (conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED

theorem planNewColdMask_eq : planNewColdMask = 25#u8 := by
  simp only [planNewColdMask, conn.COLD_TX_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]
  decide

/-- What a run of `plan_no_resend` answers. -/
inductive PlanNoResendRun (self : conn.Conn B E) : output.Planned → Prop
  /-- `unsent = 0`, `fin = .None`, and `keep_alive_owed = .No`: `plan_ack` + `segment_or_nothing`. -/
  | ack_only {o : Option output.Plan} {out : output.Planned}
      (unsent_zero : conn.Conn.unsent iR iM eR eM self = ok 0#u64)
      (no_fin : self.incarnation.send.fin = .None)
      (no_keep_alive : self.incarnation.keep_alive_owed = .No)
      (ack_ok : output.Conn.plan_ack iR iM eR eM self = ok o)
      (seg_ok : output.segment_or_nothing o = ok out) :
      PlanNoResendRun self out
  /-- Not `ack_only` and a cold bit is set: delegate to `plan_new_cold`. -/
  | cold {unsent : U64} {out : output.Planned}
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok unsent)
      (not_ack_only : unsent = 0#u64 →
        ¬ (self.incarnation.send.fin = .None ∧ self.incarnation.keep_alive_owed = .No))
      (is_cold : (self.incarnation.cold_mask &&& planNewColdMask) ≠ 0#u8)
      (cold_ok : output.Conn.plan_new_cold iR iM eR eM self unsent = ok out) :
      PlanNoResendRun self out
  /-- `unsent = 0`, not `ack_only`, and cold bits clear: `plan_new_text` with zero unsent/text. -/
  | warm_zero {out : output.Planned}
      (unsent_zero : conn.Conn.unsent iR iM eR eM self = ok 0#u64)
      (not_ack_only :
        ¬ (self.incarnation.send.fin = .None ∧ self.incarnation.keep_alive_owed = .No))
      (not_cold : (self.incarnation.cold_mask &&& planNewColdMask) = 0#u8)
      (text_ok : output.Conn.plan_new_text iR iM eR eM self 0#u64 0#u64 = ok out) :
      PlanNoResendRun self out
  /-- `unsent > 0` and cold bits clear: `sendable_unsent` then `plan_new_text`. -/
  | warm_pos {unsent text : U64} {out : output.Planned}
      (unsent_ok : conn.Conn.unsent iR iM eR eM self = ok unsent)
      (unsent_pos : 0 < unsent.val)
      (not_cold : (self.incarnation.cold_mask &&& planNewColdMask) = 0#u8)
      (sendable_ok : output.Conn.sendable_unsent iR iM eR eM self unsent
        self.incarnation.agreed.send_mss = ok text)
      (text_ok : output.Conn.plan_new_text iR iM eR eM self unsent text = ok out) :
      PlanNoResendRun self out

/-- `PlanNoResendRun` is deterministic. -/
theorem PlanNoResendRun.det {self : conn.Conn B E} {r1 r2 : output.Planned}
    (h1 : PlanNoResendRun iR iM eR eM self r1)
    (h2 : PlanNoResendRun iR iM eR eM self r2) : r1 = r2 := by
  match h1, h2 with
  | .ack_only (ack_ok := ha1) (seg_ok := hs1) ..,
    .ack_only (ack_ok := ha2) (seg_ok := hs2) .. =>
    rw [ha1, Result.ok.injEq] at ha2
    subst ha2
    rw [hs1, Result.ok.injEq] at hs2
    exact hs2
  | .ack_only (unsent_zero := hu1) (no_fin := hf) (no_keep_alive := hk) ..,
    .cold (unsent_ok := hu2) (not_ack_only := hnao) .. =>
    rw [hu1, Result.ok.injEq] at hu2
    exact absurd ⟨hf, hk⟩ (hnao hu2.symm)
  | .cold (unsent_ok := hu2) (not_ack_only := hnao) ..,
    .ack_only (unsent_zero := hu1) (no_fin := hf) (no_keep_alive := hk) .. =>
    rw [hu1, Result.ok.injEq] at hu2
    exact absurd ⟨hf, hk⟩ (hnao hu2.symm)
  | .ack_only (no_fin := hf) (no_keep_alive := hk) .., .warm_zero (not_ack_only := hnao) ..
  | .warm_zero (not_ack_only := hnao) .., .ack_only (no_fin := hf) (no_keep_alive := hk) .. =>
    exact absurd ⟨hf, hk⟩ hnao
  | .ack_only (unsent_zero := hu1) .., .warm_pos (unsent_ok := hu2) (unsent_pos := hp) ..
  | .warm_pos (unsent_ok := hu2) (unsent_pos := hp) .., .ack_only (unsent_zero := hu1) .. =>
    rw [hu1, Result.ok.injEq] at hu2
    subst hu2
    cases hp
  | .cold (unsent_ok := hu1) (cold_ok := hc1) ..,
    .cold (unsent_ok := hu2) (cold_ok := hc2) .. =>
    rw [hu1, Result.ok.injEq] at hu2
    subst hu2
    rw [hc1, Result.ok.injEq] at hc2
    exact hc2
  | .cold (is_cold := hc) .., .warm_zero (not_cold := hnc) ..
  | .cold (is_cold := hc) .., .warm_pos (not_cold := hnc) ..
  | .warm_zero (not_cold := hnc) .., .cold (is_cold := hc) ..
  | .warm_pos (not_cold := hnc) .., .cold (is_cold := hc) .. =>
    exact absurd hnc hc
  | .warm_zero (text_ok := ht1) .., .warm_zero (text_ok := ht2) .. =>
    rw [ht1, Result.ok.injEq] at ht2
    exact ht2
  | .warm_zero (unsent_zero := hu1) .., .warm_pos (unsent_ok := hu2) (unsent_pos := hp) ..
  | .warm_pos (unsent_ok := hu2) (unsent_pos := hp) .., .warm_zero (unsent_zero := hu1) .. =>
    rw [hu1, Result.ok.injEq] at hu2
    subst hu2
    cases hp
  | .warm_pos (unsent_ok := hu1) (sendable_ok := hs1) (text_ok := ht1) ..,
    .warm_pos (unsent_ok := hu2) (sendable_ok := hs2) (text_ok := ht2) .. =>
    rw [hu1, Result.ok.injEq] at hu2
    subst hu2
    rw [hs1, Result.ok.injEq] at hs2
    subst hs2
    rw [ht1, Result.ok.injEq] at ht2
    exact ht2

private theorem self_eq_agreed (self : conn.Conn B E) :
    { self with incarnation := { self.incarnation with agreed := self.incarnation.agreed } } = self :=
  rfl

private theorem fin_match_eq (self : conn.Conn B E) :
    (match self.incarnation.send.fin with
      | conn.Fin.None => ok (conn.Fin.None, true)
      | conn.Fin.Queued => ok (conn.Fin.Queued, false)
      | conn.Fin.Sent _ => ok (self.incarnation.send.fin, false)) =
      ok (self.incarnation.send.fin,
        match self.incarnation.send.fin with | .None => true | _ => false) := by
  cases self.incarnation.send.fin <;> rfl

private theorem ka_match_eq (self : conn.Conn B E) :
    (match self.incarnation.keep_alive_owed with
      | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
      | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)) =
      ok (self.incarnation.keep_alive_owed,
        match self.incarnation.keep_alive_owed with | .No => false | .Owed => true) := by
  cases self.incarnation.keep_alive_owed <;> rfl

private theorem ack_cond_iff (self : conn.Conn B E) :
    ((match self.incarnation.send.fin with | .None => true | _ => false) &&
      (¬ ((match self.incarnation.keep_alive_owed with | .No => false | .Owed => true) = true))) = true ↔
      self.incarnation.send.fin = .None ∧ self.incarnation.keep_alive_owed = .No := by
  cases self.incarnation.send.fin <;> cases self.incarnation.keep_alive_owed <;> simp

private theorem self_eq_fin_ka_id (self : conn.Conn B E) :
    { self with
      incarnation :=
        { self.incarnation with
          keep_alive_owed := self.incarnation.keep_alive_owed,
          send := { self.incarnation.send with fin := self.incarnation.send.fin } } } = self :=
  rfl

private theorem self_eq_fin_ka_agreed_id (self : conn.Conn B E) :
    { self with
      incarnation :=
        { self.incarnation with
          keep_alive_owed := self.incarnation.keep_alive_owed,
          agreed := self.incarnation.agreed,
          send := { self.incarnation.send with fin := self.incarnation.send.fin } } } = self :=
  rfl

private theorem cold_or_pos_to_run {self : conn.Conn B E} {unsent : U64} {out : output.Planned}
    (hu : conn.Conn.unsent iR iM eR eM self = ok unsent)
    (hnao : unsent = 0#u64 →
      ¬ (self.incarnation.send.fin = .None ∧ self.incarnation.keep_alive_owed = .No))
    (h : (do
      let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
      let i1 ← lift (i ||| conn.COLD_LIMITED)
      let i2 ← lift (self.incarnation.cold_mask &&& i1)
      if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM self unsent
      else
        let (a, text) ←
          if unsent > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM self unsent
              self.incarnation.agreed.send_mss
            ok (self.incarnation.agreed, text1)
          else ok (self.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM
          { self with incarnation := { self.incarnation with agreed := a } }
          unsent text) = ok out) :
    PlanNoResendRun iR iM eR eM self out := by
  simp only [lift, bind_ok] at h
  by_cases hc : (self.incarnation.cold_mask &&& planNewColdMask) = 0#u8
  · have hne : ((self.incarnation.cold_mask &&& planNewColdMask) != 0#u8) = false :=
      bne_eq_false_iff_eq.mpr hc
    simp only [planNewColdMask] at hne
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨a, text⟩, hp, h1⟩ := bind_ok_inv h
    split at hp
    · rename_i hgt
      have hpos : 0 < unsent.val := hgt
      obtain ⟨text1, htext1, haq⟩ := bind_ok_inv hp
      obtain ⟨ra, rt⟩ := Prod.mk.inj (ok_inj haq)
      subst ra rt
      change output.Conn.plan_new_text iR iM eR eM self unsent text1 = ok out at h1
      exact .warm_pos hu hpos hc htext1 h1
    · rename_i hle
      have hzeq : unsent = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos (fun hlt => hle hlt))
      subst hzeq
      obtain ⟨ra, rt⟩ := Prod.mk.inj (ok_inj hp)
      subst ra rt
      change output.Conn.plan_new_text iR iM eR eM self 0#u64 0#u64 = ok out at h1
      exact .warm_zero hu (hnao rfl) hc h1
  · have hne : ((self.incarnation.cold_mask &&& planNewColdMask) != 0#u8) = true :=
      bne_iff_ne.mpr hc
    simp only [planNewColdMask] at hne
    simp only [hne, ↓reduceIte] at h
    exact .cold hu hnao hc h

private theorem cold_or_pos_of_run {self : conn.Conn B E} {unsent : U64} {out : output.Planned}
    (hcold : (self.incarnation.cold_mask &&& planNewColdMask) = 0#u8 →
      if unsent > 0#u64 then
        ∃ text, output.Conn.sendable_unsent iR iM eR eM self unsent
          self.incarnation.agreed.send_mss = ok text ∧
          output.Conn.plan_new_text iR iM eR eM self unsent text = ok out
      else output.Conn.plan_new_text iR iM eR eM self unsent 0#u64 = ok out)
    (hset : (self.incarnation.cold_mask &&& planNewColdMask) ≠ 0#u8 →
      output.Conn.plan_new_cold iR iM eR eM self unsent = ok out) :
    (do
      let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
      let i1 ← lift (i ||| conn.COLD_LIMITED)
      let i2 ← lift (self.incarnation.cold_mask &&& i1)
      if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM self unsent
      else
        let (a, text) ←
          if unsent > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM self unsent
              self.incarnation.agreed.send_mss
            ok (self.incarnation.agreed, text1)
          else ok (self.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM
          { self with incarnation := { self.incarnation with agreed := a } }
          unsent text) = ok out := by
  simp only [lift, bind_ok]
  by_cases hc : (self.incarnation.cold_mask &&& planNewColdMask) = 0#u8
  · have hne : ((self.incarnation.cold_mask &&& planNewColdMask) != 0#u8) = false :=
      bne_eq_false_iff_eq.mpr hc
    simp only [planNewColdMask] at hne
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hc' := hcold hc
    by_cases hgt : unsent > 0#u64
    · simp only [hgt, ↓reduceIte] at hc' ⊢
      obtain ⟨text, htext, hplan⟩ := hc'
      rw [htext, bind_ok]
      simp only [bind_ok, uncurry_apply_pair, self_eq_agreed self]
      exact hplan
    · simp only [hgt, ↓reduceIte] at hc' ⊢
      simp only [bind_ok, uncurry_apply_pair, self_eq_agreed self]
      exact hc'
  · have hne : ((self.incarnation.cold_mask &&& planNewColdMask) != 0#u8) = true :=
      bne_iff_ne.mpr hc
    simp only [planNewColdMask] at hne
    simp only [hne, ↓reduceIte]
    exact hset hc

private theorem zero_tail_ack_step {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (f : conn.Fin) (ka : conn.KeepAlive)
    (hf : self.incarnation.send.fin = f) (hka : self.incarnation.keep_alive_owed = ka) :
    (do
      let o ←
        output.Conn.plan_ack iR iM eR eM
          { self with
            incarnation :=
              { self.incarnation with
                keep_alive_owed := ka,
                send := { self.incarnation.send with fin := f } } }
      output.segment_or_nothing o) =
      (do
        let o ← output.Conn.plan_ack iR iM eR eM self
        output.segment_or_nothing o) := by
  have hc : { self with
      incarnation :=
        { self.incarnation with
          keep_alive_owed := ka,
          send := { self.incarnation.send with fin := f } } } = self := by
    rw [← hf, ← hka]
  exact congrArg (fun c => do
    let o ← output.Conn.plan_ack iR iM eR eM c
    output.segment_or_nothing o) hc

private theorem zero_tail_cold_step {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (f : conn.Fin) (ka : conn.KeepAlive)
    (hf : self.incarnation.send.fin = f) (hka : self.incarnation.keep_alive_owed = ka) :
    (do
      let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
      let i1 ← lift (i ||| conn.COLD_LIMITED)
      let i2 ← lift (self.incarnation.cold_mask &&& i1)
      if i2 != 0#u8 then
        output.Conn.plan_new_cold iR iM eR eM
          { self with
            incarnation :=
              { self.incarnation with
                keep_alive_owed := ka,
                send := { self.incarnation.send with fin := f } } } 0#u64
      else
        let (a, text) ←
          if 0#u64 > 0#u64 then do
            let text1 ←
              output.Conn.sendable_unsent iR iM eR eM
                { self with
                  incarnation :=
                    { self.incarnation with
                      keep_alive_owed := ka,
                      send := { self.incarnation.send with fin := f } } } 0#u64
                self.incarnation.agreed.send_mss
            ok (self.incarnation.agreed, text1)
          else ok (self.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM
          { self with
            incarnation :=
              { self.incarnation with
                keep_alive_owed := ka,
                agreed := a,
                send := { self.incarnation.send with fin := f } } } 0#u64 text) =
      (do
        let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
        let i1 ← lift (i ||| conn.COLD_LIMITED)
        let i2 ← lift (self.incarnation.cold_mask &&& i1)
        if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM self 0#u64
        else
          let (a, text) ←
            if 0#u64 > 0#u64 then do
              let text1 ← output.Conn.sendable_unsent iR iM eR eM self 0#u64
                self.incarnation.agreed.send_mss
              ok (self.incarnation.agreed, text1)
            else ok (self.incarnation.agreed, 0#u64)
          output.Conn.plan_new_text iR iM eR eM
            { self with incarnation := { self.incarnation with agreed := a } }
            0#u64 text) := by
  have hc : ({ self with
      incarnation :=
        { self.incarnation with
          keep_alive_owed := ka,
          send := { self.incarnation.send with fin := f } } } : conn.Conn B E) = self := by
    rw [← hf, ← hka]
  exact congrArg (fun (c : conn.Conn B E) => do
    let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
    let i1 ← lift (i ||| conn.COLD_LIMITED)
    let i2 ← lift (self.incarnation.cold_mask &&& i1)
    if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM c 0#u64
    else
      let (a, text) ←
        if 0#u64 > 0#u64 then do
          let text1 ← output.Conn.sendable_unsent iR iM eR eM c 0#u64
            self.incarnation.agreed.send_mss
          ok (self.incarnation.agreed, text1)
        else ok (self.incarnation.agreed, 0#u64)
      output.Conn.plan_new_text iR iM eR eM
        { c with incarnation := { c.incarnation with agreed := a } }
        0#u64 text) hc

theorem plan_no_resend_to_run {self : conn.Conn B E} {out : output.Planned}
    (h : output.Conn.plan_no_resend iR iM eR eM self = ok out) :
    PlanNoResendRun iR iM eR eM self out := by
  unfold output.Conn.plan_no_resend at h
  obtain ⟨unsent, hu, h1⟩ := bind_ok_inv h
  by_cases hzero : unsent = 0#u64
  · subst hzero
    rw [ite_eq_left_of_eq_true (h := eq_true rfl)] at h1
    obtain ⟨⟨f, b⟩, hf, h2⟩ := bind_ok_inv h1
    obtain ⟨⟨ka, b1⟩, hka, h3⟩ := bind_ok_inv h2
    have hfin : f = self.incarnation.send.fin ∧
        (b = true ↔ self.incarnation.send.fin = .None) := by
      cases tag : self.incarnation.send.fin
      · rw [tag] at hf; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hf)
        exact ⟨rfl, Iff.intro (fun _ => rfl) (fun _ => rfl)⟩
      · rw [tag] at hf; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hf)
        exact ⟨rfl, Iff.intro (fun e => by cases e) (fun e => by cases e)⟩
      · rw [tag] at hf; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hf)
        exact ⟨rfl, Iff.intro (fun e => by cases e) (fun e => by cases e)⟩
    have hkao : ka = self.incarnation.keep_alive_owed ∧
        (b1 = true ↔ self.incarnation.keep_alive_owed = .Owed) := by
      cases tag : self.incarnation.keep_alive_owed
      · rw [tag] at hka; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hka)
        exact ⟨rfl, Iff.intro (fun e => by cases e) (fun e => by cases e)⟩
      · rw [tag] at hka; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hka)
        exact ⟨rfl, Iff.intro (fun _ => rfl) (fun _ => rfl)⟩
    obtain ⟨rf, hbf⟩ := hfin
    obtain ⟨rka, hbka⟩ := hkao
    subst rf rka
    simp only [uncurry_apply_pair] at h3
    cases hb : b <;> cases hb1 : b1
    · rw [hb, hb1] at h3
      have hfalse : ¬ ((false && decide (¬ false = true)) = true) := by decide
      rw [ite_eq_right_of_eq_false (h := eq_false hfalse)] at h3
      have h3' := (zero_tail_cold_step iR iM eR eM self _ _ rfl rfl).symm.trans h3
      exact cold_or_pos_to_run iR iM eR eM hu
        (fun _ hbad => absurd hbad.left (mt hbf.mpr (by rw [hb]; intro e; cases e))) h3'
    · rw [hb, hb1] at h3
      have hfalse : ¬ ((false && decide (¬ true = true)) = true) := by decide
      rw [ite_eq_right_of_eq_false (h := eq_false hfalse)] at h3
      have h3' := (zero_tail_cold_step iR iM eR eM self _ _ rfl rfl).symm.trans h3
      exact cold_or_pos_to_run iR iM eR eM hu
        (fun _ hbad => absurd hbad.left (mt hbf.mpr (by rw [hb]; intro e; cases e))) h3'
    · rw [hb, hb1] at h3
      have htrue : (true && decide (¬ false = true)) = true := by decide
      rw [ite_eq_left_of_eq_true (h := eq_true htrue)] at h3
      have hfn : self.incarnation.send.fin = .None := hbf.mp hb
      have hkn : self.incarnation.keep_alive_owed = .No := by
        cases tag : self.incarnation.keep_alive_owed
        · rfl
        · exact absurd (hbka.mpr tag) (by rw [hb1]; intro e; cases e)
      change (do let o ← output.Conn.plan_ack iR iM eR eM self; output.segment_or_nothing o) = ok out at h3
      obtain ⟨o, ho, hseg⟩ := bind_ok_inv h3
      exact .ack_only hu hfn hkn ho hseg
    · rw [hb, hb1] at h3
      have hfalse : ¬ ((true && decide (¬ true = true)) = true) := by decide
      rw [ite_eq_right_of_eq_false (h := eq_false hfalse)] at h3
      have h3' := (zero_tail_cold_step iR iM eR eM self _ _ rfl rfl).symm.trans h3
      have hko : self.incarnation.keep_alive_owed = .Owed := hbka.mp hb1
      exact cold_or_pos_to_run iR iM eR eM hu
        (fun _ hbad => by rw [hko] at hbad; cases hbad.right) h3'
  · rw [ite_eq_right_of_eq_false (h := eq_false hzero)] at h1
    exact cold_or_pos_to_run iR iM eR eM hu (fun hz => absurd hz hzero) h1

private theorem zero_non_ack_ka_step (self : conn.Conn B E) (f : conn.Fin) (b : Bool)
    {out : output.Planned}
    (hfin : self.incarnation.send.fin = f) (hb : b = true → f = .None)
    (hnao : ¬ (self.incarnation.send.fin = .None ∧ self.incarnation.keep_alive_owed = .No))
    (tail : (do
      let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
      let i1 ← lift (i ||| conn.COLD_LIMITED)
      let i2 ← lift (self.incarnation.cold_mask &&& i1)
      if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM self 0#u64
      else
        let (a, text) ←
          if 0#u64 > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM self 0#u64
              self.incarnation.agreed.send_mss
            ok (self.incarnation.agreed, text1)
          else ok (self.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM
          { self with incarnation := { self.incarnation with agreed := a } }
          0#u64 text) = ok out) :
    (do
      let (ka, b1) ←
        match self.incarnation.keep_alive_owed with
        | .No => ok (conn.KeepAlive.No, false)
        | .Owed => ok (conn.KeepAlive.Owed, true)
      if (b && decide (¬ b1 = true)) = true then do
        let o ←
          output.Conn.plan_ack iR iM eR eM
            { self with
              incarnation :=
                { self.incarnation with
                  keep_alive_owed := ka,
                  send := { self.incarnation.send with fin := f } } }
        output.segment_or_nothing o
      else
        let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
        let i1 ← lift (i ||| conn.COLD_LIMITED)
        let i2 ← lift (self.incarnation.cold_mask &&& i1)
        if i2 != 0#u8 then
          output.Conn.plan_new_cold iR iM eR eM
            { self with
              incarnation :=
                { self.incarnation with
                  keep_alive_owed := ka,
                  send := { self.incarnation.send with fin := f } } } 0#u64
        else
          let (a, text) ←
            if 0#u64 > 0#u64 then do
              let text1 ←
                output.Conn.sendable_unsent iR iM eR eM
                  { self with
                    incarnation :=
                      { self.incarnation with
                        keep_alive_owed := ka,
                        send := { self.incarnation.send with fin := f } } } 0#u64
                  self.incarnation.agreed.send_mss
              ok (self.incarnation.agreed, text1)
            else ok (self.incarnation.agreed, 0#u64)
          output.Conn.plan_new_text iR iM eR eM
            { self with
              incarnation :=
                { self.incarnation with
                  keep_alive_owed := ka,
                  agreed := a,
                  send := { self.incarnation.send with fin := f } } } 0#u64 text) = ok out := by
  split
  · rename_i hka
    rw [bind_ok, uncurry_apply_pair]
    by_cases hbt : b = true
    · exact absurd ⟨hfin.trans (hb hbt), hka⟩ hnao
    · have hfalse : ¬ ((b && decide (¬ false = true)) = true) := by
        intro hc
        exact hbt (Bool.and_elim_left hc)
      rw [ite_eq_right_of_eq_false (h := eq_false hfalse)]
      exact (zero_tail_cold_step iR iM eR eM self _ _ hfin hka).trans tail
  · rename_i hka
    rw [bind_ok, uncurry_apply_pair]
    have hfalse : ¬ ((b && decide (¬ true = true)) = true) := by
      cases b <;> decide
    rw [ite_eq_right_of_eq_false (h := eq_false hfalse)]
    exact (zero_tail_cold_step iR iM eR eM self _ _ hfin hka).trans tail

private theorem zero_non_ack_body (self : conn.Conn B E) {out : output.Planned}
    (hnao : ¬ (self.incarnation.send.fin = .None ∧ self.incarnation.keep_alive_owed = .No))
    (tail : (do
      let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
      let i1 ← lift (i ||| conn.COLD_LIMITED)
      let i2 ← lift (self.incarnation.cold_mask &&& i1)
      if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM self 0#u64
      else
        let (a, text) ←
          if 0#u64 > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM self 0#u64
              self.incarnation.agreed.send_mss
            ok (self.incarnation.agreed, text1)
          else ok (self.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM
          { self with incarnation := { self.incarnation with agreed := a } }
          0#u64 text) = ok out) :
    (do
      let (f, b) ←
        match self.incarnation.send.fin with
        | .None => ok (conn.Fin.None, true)
        | .Queued => ok (conn.Fin.Queued, false)
        | .Sent _ => ok (self.incarnation.send.fin, false)
      let (ka, b1) ←
        match self.incarnation.keep_alive_owed with
        | .No => ok (conn.KeepAlive.No, false)
        | .Owed => ok (conn.KeepAlive.Owed, true)
      if (b && decide (¬ b1 = true)) = true then do
        let o ←
          output.Conn.plan_ack iR iM eR eM
            { self with
              incarnation :=
                { self.incarnation with
                  keep_alive_owed := ka,
                  send := { self.incarnation.send with fin := f } } }
        output.segment_or_nothing o
      else
        let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
        let i1 ← lift (i ||| conn.COLD_LIMITED)
        let i2 ← lift (self.incarnation.cold_mask &&& i1)
        if i2 != 0#u8 then
          output.Conn.plan_new_cold iR iM eR eM
            { self with
              incarnation :=
                { self.incarnation with
                  keep_alive_owed := ka,
                  send := { self.incarnation.send with fin := f } } } 0#u64
        else
          let (a, text) ←
            if 0#u64 > 0#u64 then do
              let text1 ←
                output.Conn.sendable_unsent iR iM eR eM
                  { self with
                    incarnation :=
                      { self.incarnation with
                        keep_alive_owed := ka,
                        send := { self.incarnation.send with fin := f } } } 0#u64
                  self.incarnation.agreed.send_mss
              ok (self.incarnation.agreed, text1)
            else ok (self.incarnation.agreed, 0#u64)
          output.Conn.plan_new_text iR iM eR eM
            { self with
              incarnation :=
                { self.incarnation with
                  keep_alive_owed := ka,
                  agreed := a,
                  send := { self.incarnation.send with fin := f } } } 0#u64 text) = ok out := by
  split
  · rename_i hfin
    rw [bind_ok, uncurry_apply_pair]
    exact zero_non_ack_ka_step iR iM eR eM self .None true hfin (fun _ => rfl) hnao tail
  · rename_i hfin
    rw [bind_ok, uncurry_apply_pair]
    exact zero_non_ack_ka_step iR iM eR eM self .Queued false hfin
      (fun hc => absurd hc Bool.false_ne_true) hnao tail
  · rw [bind_ok, uncurry_apply_pair]
    exact zero_non_ack_ka_step iR iM eR eM self _ false rfl
      (fun hc => absurd hc Bool.false_ne_true) hnao tail

theorem plan_no_resend_of_run {self : conn.Conn B E} {out : output.Planned}
    (run : PlanNoResendRun iR iM eR eM self out) :
    output.Conn.plan_no_resend iR iM eR eM self = ok out := by
  unfold output.Conn.plan_no_resend
  match run with
  | .ack_only (unsent_zero := hu) (no_fin := hf) (no_keep_alive := hka)
      (ack_ok := ha) (seg_ok := hs) =>
    rw [hu, bind_ok, ite_eq_left_of_eq_true (h := eq_true rfl)]
    split
    · rw [bind_ok, uncurry_apply_pair]
      split
      · rw [bind_ok, uncurry_apply_pair]
        have hcond : (true && decide (¬ false = true)) = true := rfl
        rw [ite_eq_left_of_eq_true (h := eq_true hcond)]
        refine (zero_tail_ack_step iR iM eR eM self .None .No hf hka).trans ?_
        rw [ha, bind_ok, hs]
      · rename_i hbad; rw [hka] at hbad; cases hbad
    · rename_i hbad; rw [hf] at hbad; cases hbad
    · rename_i hbad; rw [hf] at hbad; cases hbad
  | .cold (unsent := unsent) (unsent_ok := hu) (not_ack_only := hnao)
      (is_cold := hcold) (cold_ok := hcok) =>
    rw [hu, bind_ok]
    by_cases hzero : unsent = 0#u64
    · subst hzero
      rw [ite_eq_left_of_eq_true (h := eq_true rfl)]
      have tail := cold_or_pos_of_run iR iM eR eM
        (fun hnc => absurd hnc hcold) (fun _ => hcok)
      exact zero_non_ack_body iR iM eR eM self (hnao rfl) tail
    · rw [ite_eq_right_of_eq_false (h := eq_false hzero)]
      exact cold_or_pos_of_run iR iM eR eM (fun hnc => absurd hnc hcold) (fun _ => hcok)
  | .warm_zero (unsent_zero := hu) (not_ack_only := hnao) (not_cold := hnc)
      (text_ok := ht) =>
    rw [hu, bind_ok, ite_eq_left_of_eq_true (h := eq_true rfl)]
    have h0 : ¬ ((0#u64 : U64) > 0#u64) := Nat.not_lt_zero 0
    have tail := cold_or_pos_of_run iR iM eR eM
      (fun _ => by rw [ite_eq_right_of_eq_false (h := eq_false h0)]; exact ht)
      (fun hc => absurd hnc hc)
    exact zero_non_ack_body iR iM eR eM self hnao tail
  | .warm_pos (unsent := unsent) (unsent_ok := hu) (unsent_pos := hp) (not_cold := hnc)
      (sendable_ok := hs) (text_ok := ht) =>
    have hne : unsent ≠ 0#u64 := fun hz => by rw [hz] at hp; cases hp
    rw [hu, bind_ok, ite_eq_right_of_eq_false (h := eq_false hne)]
    have hgt : unsent > 0#u64 := hp
    exact cold_or_pos_of_run iR iM eR eM
      (fun _ => by rw [ite_eq_left_of_eq_true (h := eq_true hgt)]; exact ⟨_, hs, ht⟩)
      (fun hc => absurd hnc hc)

/-- The effect lemma of `plan_no_resend`, the only proof that unfolds it. -/
theorem plan_no_resend_effect (self : conn.Conn B E) (out : output.Planned) :
    output.Conn.plan_no_resend iR iM eR eM self = ok out ↔ PlanNoResendRun iR iM eR eM self out :=
  ⟨plan_no_resend_to_run iR iM eR eM, plan_no_resend_of_run iR iM eR eM⟩

end TcpEffect
