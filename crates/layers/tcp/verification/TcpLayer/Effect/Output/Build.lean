import FictionetLayerTcp.Groups.output_Conn_window_field
import Library
import FictionetLayerTcp.Groups.output_Conn_build

/-! # `Conn::build`, the one place proofs read it

`build` picks the 16-bit window (`window_field`), checks `needs_full_header`,
and either asks `full_header_len` directly or uses the fast fixed header
(`20` bytes when timestamps are off, `32` bytes when on) whenever `plan.text`
fits in `65515 - header`, falling back to `full_header_len` otherwise.

`build_effect` states all five outcomes as `BuildRun`. This is the only file
that unfolds `output.Conn.build`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Fast-path header length from `stamps`: `20` when off, `32` when on. -/
def buildFastHeader : conn.Stamps → Usize
  | .Off => 20#usize
  | .On => 32#usize

/-- Fast-path maximum payload length (`65515 - header`) before full length check. -/
def buildFastCap : conn.Stamps → Usize
  | .Off => 65495#usize
  | .On => 65483#usize

/-- What a run of `output.Conn.build` answers. -/
inductive BuildRun (self : conn.Conn B E) (plan : output.Plan) : Option output.Built → Prop
  /-- Full header path needed, and `full_header_len` declined (`none`). -/
  | full_none {window : U16}
      (window_ok : output.Conn.window_field iR iM eR eM self plan.flags = ok window)
      (needs_full : output.Conn.needs_full_header iR iM eR eM self plan = ok true)
      (header_ok : output.Conn.full_header_len iR iM eR eM self plan window
        (UScalar.cast .Usize plan.text) = ok none) :
      BuildRun self plan none
  /-- Full header path needed, and `full_header_len` returned `some header`. -/
  | full_some {window : U16} {header : Usize}
      (window_ok : output.Conn.window_field iR iM eR eM self plan.flags = ok window)
      (needs_full : output.Conn.needs_full_header iR iM eR eM self plan = ok true)
      (header_ok : output.Conn.full_header_len iR iM eR eM self plan window
        (UScalar.cast .Usize plan.text) = ok (some header)) :
      BuildRun self plan (some { plan, header, window })
  /-- Fast header path fits within `65515` bytes total. -/
  | fast {window : U16}
      (window_ok : output.Conn.window_field iR iM eR eM self plan.flags = ok window)
      (not_full : output.Conn.needs_full_header iR iM eR eM self plan = ok false)
      (fits : UScalar.cast .Usize plan.text ≤ buildFastCap self.incarnation.agreed.stamps) :
      BuildRun self plan
        (some { plan, header := buildFastHeader self.incarnation.agreed.stamps, window })
  /-- Fast header path exceeds `65515` bytes total, and `full_header_len` declined (`none`). -/
  | fallback_none {window : U16}
      (window_ok : output.Conn.window_field iR iM eR eM self plan.flags = ok window)
      (not_full : output.Conn.needs_full_header iR iM eR eM self plan = ok false)
      (exceeds : ¬ (UScalar.cast .Usize plan.text ≤ buildFastCap self.incarnation.agreed.stamps))
      (header_ok : output.Conn.full_header_len iR iM eR eM self plan window
        (UScalar.cast .Usize plan.text) = ok none) :
      BuildRun self plan none
  /-- Fast header path exceeds `65515` bytes total, and `full_header_len` returned `some header`. -/
  | fallback_some {window : U16} {header : Usize}
      (window_ok : output.Conn.window_field iR iM eR eM self plan.flags = ok window)
      (not_full : output.Conn.needs_full_header iR iM eR eM self plan = ok false)
      (exceeds : ¬ (UScalar.cast .Usize plan.text ≤ buildFastCap self.incarnation.agreed.stamps))
      (header_ok : output.Conn.full_header_len iR iM eR eM self plan window
        (UScalar.cast .Usize plan.text) = ok (some header)) :
      BuildRun self plan (some { plan, header, window })

private theorem with_stamps_eq (c : conn.Conn B E) (s : conn.Stamps)
    (hs : c.incarnation.agreed.stamps = s) :
    { c with
      incarnation :=
        { c.incarnation with
          agreed := { c.incarnation.agreed with stamps := s } } } = c := by
  rw [← hs]

private theorem fast_sub_off : (65515#usize - 20#usize) = ok 65495#usize :=
  (Library.sub_iff 65515#usize 20#usize 65495#usize).mpr rfl

private theorem fast_sub_on : (65515#usize - 32#usize) = ok 65483#usize :=
  (Library.sub_iff 65515#usize 32#usize 65483#usize).mpr rfl

private theorem fullTail_to_run {self : conn.Conn B E} {plan : output.Plan}
    {window : U16} {out : Option output.Built}
    (h : (do
      let o ← output.Conn.full_header_len iR iM eR eM self plan window
        (UScalar.cast .Usize plan.text)
      match o with
      | none => ok none
      | some header => ok (some { plan, header, window })) = ok out) :
    (output.Conn.full_header_len iR iM eR eM self plan window
      (UScalar.cast .Usize plan.text) = ok none ∧ out = none) ∨
    (∃ header, output.Conn.full_header_len iR iM eR eM self plan window
      (UScalar.cast .Usize plan.text) = ok (some header) ∧
      out = some { plan, header, window }) := by
  obtain ⟨o, ho, hmatch⟩ := Library.bind_ok_inv h
  cases o with
  | none => exact Or.inl ⟨ho, (Library.ok_inj hmatch).symm⟩
  | some header => exact Or.inr ⟨header, ho, (Library.ok_inj hmatch).symm⟩

private theorem fastTail_to_run {self : conn.Conn B E} {plan : output.Plan}
    {window : U16} (cap hdr : Usize) {out : Option output.Built}
    (hwin : output.Conn.window_field iR iM eR eM self plan.flags = ok window)
    (hnf : output.Conn.needs_full_header iR iM eR eM self plan = ok false)
    (hcap_eq : buildFastCap self.incarnation.agreed.stamps = cap)
    (hhdr_eq : buildFastHeader self.incarnation.agreed.stamps = hdr)
    (h5 : (if UScalar.cast .Usize plan.text ≤ cap
      then ok (some ({ plan, header := hdr, window } : output.Built))
      else do
        let o ←
          output.Conn.full_header_len iR iM eR eM self plan window
            (UScalar.cast .Usize plan.text)
        match o with
        | none => ok none
        | some header1 =>
          ok (some ({ plan, header := header1, window } : output.Built))) = ok out) :
    BuildRun iR iM eR eM self plan out := by
  by_cases hfit : UScalar.cast .Usize plan.text ≤ cap
  · simp only [hfit, ↓reduceIte] at h5
    obtain rfl := (Library.ok_inj h5).symm
    have hfast : BuildRun iR iM eR eM self plan
        (some { plan, header := buildFastHeader self.incarnation.agreed.stamps, window }) :=
      .fast hwin hnf (by rw [hcap_eq]; exact hfit)
    rw [hhdr_eq] at hfast
    exact hfast
  · simp only [hfit, ↓reduceIte] at h5
    have hex : ¬ (UScalar.cast .Usize plan.text ≤ buildFastCap self.incarnation.agreed.stamps) := by
      rw [hcap_eq]
      exact hfit
    rcases fullTail_to_run iR iM eR eM h5 with ⟨ho, rfl⟩ | ⟨header1, ho, rfl⟩
    · exact .fallback_none hwin hnf hex ho
    · exact .fallback_some hwin hnf hex ho

theorem build_to_run {self : conn.Conn B E} {plan : output.Plan} {out : Option output.Built}
    (h : output.Conn.build iR iM eR eM self plan = ok out) :
    BuildRun iR iM eR eM self plan out := by
  unfold output.Conn.build at h
  obtain ⟨window, hwin, h1⟩ := Library.bind_ok_inv h
  simp only [lift, bind_ok] at h1
  obtain ⟨needsFull, hnf, h2⟩ := Library.bind_ok_inv h1
  cases needsFull with
  | true =>
    simp only [↓reduceIte] at h2
    rcases fullTail_to_run iR iM eR eM h2 with ⟨ho, rfl⟩ | ⟨header, ho, rfl⟩
    · exact .full_none hwin hnf ho
    · exact .full_some hwin hnf ho
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    cases hst : self.incarnation.agreed.stamps with
    | Off =>
      simp only [hst, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        fast_sub_off] at h2
      rw [with_stamps_eq self .Off hst] at h2
      exact fastTail_to_run iR iM eR eM 65495#usize 20#usize hwin hnf
        (by simp only [hst, buildFastCap]) (by simp only [hst, buildFastHeader]) h2
    | On =>
      simp only [hst, bind_ok, uncurry_apply_pair, ↓reduceIte, fast_sub_on] at h2
      rw [with_stamps_eq self .On hst] at h2
      exact fastTail_to_run iR iM eR eM 65483#usize 32#usize hwin hnf
        (by simp only [hst, buildFastCap]) (by simp only [hst, buildFastHeader]) h2

private theorem build_false_of_run {self : conn.Conn B E} {plan : output.Plan}
    {window : U16} {out : Option output.Built}
    (hwin : output.Conn.window_field iR iM eR eM self plan.flags = ok window)
    (hnf : output.Conn.needs_full_header iR iM eR eM self plan = ok false)
    (htail :
      (UScalar.cast .Usize plan.text ≤ buildFastCap self.incarnation.agreed.stamps ∧
        out = some { plan, header := buildFastHeader self.incarnation.agreed.stamps, window }) ∨
      (¬ (UScalar.cast .Usize plan.text ≤ buildFastCap self.incarnation.agreed.stamps) ∧
        ((output.Conn.full_header_len iR iM eR eM self plan window
            (UScalar.cast .Usize plan.text) = ok none ∧ out = none) ∨
         (∃ header, output.Conn.full_header_len iR iM eR eM self plan window
            (UScalar.cast .Usize plan.text) = ok (some header) ∧
            out = some { plan, header, window })))) :
    output.Conn.build iR iM eR eM self plan = ok out := by
  unfold output.Conn.build
  rw [hwin, bind_ok]
  simp only [lift, bind_ok]
  rw [hnf, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hst : self.incarnation.agreed.stamps with
  | Off =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, fast_sub_off]
    rw [with_stamps_eq self .Off hst]
    rcases htail with ⟨hfit, rfl⟩ | ⟨hex, ⟨ho, rfl⟩ | ⟨header, ho, rfl⟩⟩
    · simp only [hst, buildFastCap] at hfit
      simp only [hfit, ↓reduceIte, hst, buildFastHeader]
    · simp only [hst, buildFastCap] at hex
      simp only [hex, ↓reduceIte, ho, bind_ok]
    · simp only [hst, buildFastCap] at hex
      simp only [hex, ↓reduceIte, ho, bind_ok]
  | On =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, fast_sub_on]
    rw [with_stamps_eq self .On hst]
    rcases htail with ⟨hfit, rfl⟩ | ⟨hex, ⟨ho, rfl⟩ | ⟨header, ho, rfl⟩⟩
    · simp only [hst, buildFastCap] at hfit
      simp only [hfit, ↓reduceIte, hst, buildFastHeader]
    · simp only [hst, buildFastCap] at hex
      simp only [hex, ↓reduceIte, ho, bind_ok]
    · simp only [hst, buildFastCap] at hex
      simp only [hex, ↓reduceIte, ho, bind_ok]

theorem build_of_run {self : conn.Conn B E} {plan : output.Plan} {out : Option output.Built}
    (run : BuildRun iR iM eR eM self plan out) :
    output.Conn.build iR iM eR eM self plan = ok out := by
  match run with
  | .full_none (window_ok := hwin) (needs_full := hnf) (header_ok := ho) =>
    unfold output.Conn.build
    rw [hwin, bind_ok]
    simp only [lift, bind_ok]
    rw [hnf, bind_ok]
    simp only [↓reduceIte, ho, bind_ok]
  | .full_some (window_ok := hwin) (needs_full := hnf) (header_ok := ho) =>
    unfold output.Conn.build
    rw [hwin, bind_ok]
    simp only [lift, bind_ok]
    rw [hnf, bind_ok]
    simp only [↓reduceIte, ho, bind_ok]
  | .fast (window_ok := hwin) (not_full := hnf) (fits := hfit) =>
    exact build_false_of_run iR iM eR eM hwin hnf (Or.inl ⟨hfit, rfl⟩)
  | .fallback_none (window_ok := hwin) (not_full := hnf) (exceeds := hex) (header_ok := ho) =>
    exact build_false_of_run iR iM eR eM hwin hnf (Or.inr ⟨hex, Or.inl ⟨ho, rfl⟩⟩)
  | .fallback_some (window_ok := hwin) (not_full := hnf) (exceeds := hex) (header_ok := ho) =>
    exact build_false_of_run iR iM eR eM hwin hnf (Or.inr ⟨hex, Or.inr ⟨_, ho, rfl⟩⟩)

/-- `BuildRun` is deterministic. -/
theorem BuildRun.det {self : conn.Conn B E} {plan : output.Plan} {r1 r2 : Option output.Built}
    (h1 : BuildRun iR iM eR eM self plan r1)
    (h2 : BuildRun iR iM eR eM self plan r2) : r1 = r2 := by
  have e1 := build_of_run iR iM eR eM h1
  have e2 := build_of_run iR iM eR eM h2
  exact Library.ok_inj (e1.symm.trans e2)

/-- The effect lemma of `build`, the only proof that unfolds it. -/
theorem build_effect (self : conn.Conn B E) (plan : output.Plan) (out : Option output.Built) :
    output.Conn.build iR iM eR eM self plan = ok out ↔
      BuildRun iR iM eR eM self plan out :=
  ⟨build_to_run iR iM eR eM, build_of_run iR iM eR eM⟩

/-- Any segment built by `build` keeps `plan` as its `plan` field. -/
theorem build_plan {self : conn.Conn B E} {plan : output.Plan} {built : output.Built}
    (h : output.Conn.build iR iM eR eM self plan = ok (some built)) :
    built.plan = plan := by
  have hrun : ∀ {out : Option output.Built},
      BuildRun iR iM eR eM self plan out → out = some built → built.plan = plan := by
    intro out run hsome
    match run with
    | .full_none .. | .fallback_none .. => cases hsome
    | .full_some .. | .fast .. | .fallback_some .. =>
      obtain rfl := Option.some.inj hsome
      rfl
  exact hrun ((build_effect iR iM eR eM self plan (some built)).mp h) rfl

/-- Any segment built by `build` keeps the window from `window_field`. -/
theorem build_window {self : conn.Conn B E} {plan : output.Plan} {built : output.Built}
    (h : output.Conn.build iR iM eR eM self plan = ok (some built)) :
    output.Conn.window_field iR iM eR eM self plan.flags = ok built.window := by
  have hrun : ∀ {out : Option output.Built},
      BuildRun iR iM eR eM self plan out → out = some built →
      output.Conn.window_field iR iM eR eM self plan.flags = ok built.window := by
    intro out run hsome
    match run with
    | .full_none .. | .fallback_none .. => cases hsome
    | .full_some (window_ok := hwin) ..
    | .fast (window_ok := hwin) ..
    | .fallback_some (window_ok := hwin) .. =>
      obtain rfl := Option.some.inj hsome
      exact hwin
  exact hrun ((build_effect iR iM eR eM self plan (some built)).mp h) rfl

end TcpEffect
