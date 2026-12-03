import FictionetEngineDns

/-! # `Server::new` keeps the stage far from the end of the address space

`Server::new` refuses a stage arena that ends less than 65,600 octets before
the largest `usize` (`stage_fits`), so every server it makes has a stage the
reply encoder's position arithmetic fits after. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderNewBound

variable {M Z R B O S X : Type}

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-- `stage_fits len` holds exactly when `len + 65,600` is at most the largest `usize`. -/
theorem stage_fits_spec (len : Std.Usize) :
    ∃ b, responder.stage_fits len = ok b ∧ (b = true ↔ len.val + 65600 ≤ Usize.max) := by
  unfold responder.stage_fits
  have hh : responder.STAGE_HEADROOM.val = 65600 := by
    unfold responder.STAGE_HEADROOM; rfl
  have hm : (core.num.Usize.MAX).val = Usize.max := by simp [core.num.Usize.MAX]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec
    (UScalar.sub_spec (x := core.num.Usize.MAX) (y := responder.STAGE_HEADROOM)
      (by rw [hm, hh]; scalar_tac))
  rw [hi, bind_ok]
  refine ⟨decide (len ≤ i), rfl, ?_⟩
  have hiv' : i.val = Usize.max - 65600 := by rw [hiv.1, hm, hh]
  have hmax : 65600 ≤ Usize.max := by scalar_tac
  simp only [decide_eq_true_eq]
  constructor
  · intro h; have : len.val ≤ i.val := h; omega
  · intro h; show len.val ≤ i.val; omega

/-- A server `Server::new` makes has a stage arena that ends at least 65,600
octets before the largest `usize`. -/
theorem new_stage_fits (MI : responder.Memory M Z R B O S X) (config : responder.Config)
    (arenas : responder.Arenas M Z R B O S X) (s : responder.Server M Z R B O S X)
    (h : responder.Server.new MI config arenas = ok (some s)) :
    ∃ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
      st.length + 65600 ≤ Usize.max := by
  unfold responder.Server.new at h
  by_cases hudp : config.udp_payload < 512#u16
  · simp [hudp] at h
  simp only [hudp, ↓reduceIte] at h
  by_cases hnc : config.nocookie_udp_bytes_max < 512#u16
  · simp [hnc] at h
  simp only [hnc, ↓reduceIte] at h
  obtain ⟨octets, -, h⟩ := bind_eq_ok h
  obtain ⟨sections, -, h⟩ := bind_eq_ok h
  split at h
  · simp at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, hbiff⟩ := stage_fits_spec (Slice.len st)
  rw [hb, bind_ok] at h
  by_cases hfit : b = true
  · split at h
    · simp at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    simp only [ok.injEq, Option.some.injEq] at h
    subst h
    refine ⟨st, hst, ?_⟩
    have := hbiff.mp hfit
    simpa [Slice.length] using this
  · simp [hfit] at h

end DnsResponderNewBound
