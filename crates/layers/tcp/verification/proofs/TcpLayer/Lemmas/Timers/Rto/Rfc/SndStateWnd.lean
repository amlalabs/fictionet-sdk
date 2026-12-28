import TcpProtoSpec.SendStream
import TcpLayer.Inv.TopInv.OfFrame

/-! # The adopted send window in the log

Past the SYN's acknowledgment the log has adopted a send window, and its effective width never
exceeds the raw one. Before our SYN the log has not acknowledged it. -/

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRtoRfc
/-! ## 1. Pure-RFC helper: `synAcked = true → wnd.isSome = true` -/

private theorem sndStep_synAcked_imp_wnd (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : st.synAcked = true → st.wnd.isSome = true) :
    (sndStep a st pe).synAcked = true → (sndStep a st pe).wnd.isSome = true := by
  unfold sndStep
  cases pe.2 with
  | sent x =>
    dsimp only
    by_cases h1 : x.seg.header.flags.rst || keepAliveForm st x.seg
    · simp only [h1, ↓reduceIte]; exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases hiss : st.iss with
      | none =>
        by_cases hs : x.seg.isSyn
        · simp only [hs, ↓reduceIte]; exact h
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact h
      | some _ => exact h
  | received r =>
    dsimp only
    by_cases h1 : r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome
    · simp only [h1, ↓reduceIte]
      intro hsa
      by_cases hold : st.synAcked = true
      · split_ifs
        · rfl
        · exact h hold
      · have hold_f : st.synAcked = false := Bool.eq_false_iff.mpr hold
        simp only [hold_f, Bool.false_or, Bool.and_eq_true] at hsa
        have hlt : lt32 st.una r.seg.header.ack = true := hsa.2.1
        have hle2 : le32 r.seg.header.ack st.nxt = true := hsa.2.2
        have hle1 : le32 st.una r.seg.header.ack = true := by
          unfold le32; simp [hlt]
        simp [hle1, hle2, hold_f, hlt]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact h
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ => exact h

private theorem sndStep_effWnd_le_wnd (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : ∀ w, st.wnd = some w → st.effWnd ≤ w.2.2) :
    ∀ w, (sndStep a st pe).wnd = some w → (sndStep a st pe).effWnd ≤ w.2.2 := by
  unfold sndStep
  cases pe.2 with
  | sent x =>
    dsimp only
    by_cases h1 : x.seg.header.flags.rst || keepAliveForm st x.seg
    · simp only [h1, ↓reduceIte]; exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases hiss : st.iss with
      | none =>
        by_cases hs : x.seg.isSyn
        · simp only [hs, ↓reduceIte]; exact h
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact h
      | some _ => exact h
  | received r =>
    dsimp only
    by_cases h1 : r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome
    · simp only [h1, ↓reduceIte]
      split_ifs
      · intro w hw
        obtain rfl := Option.some.inj hw
        exact le_rfl
      · intro w hw
        exact (Nat.sub_le _ _).trans (h w hw)
      · exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone
      · simp only [h2, ↓reduceIte]
        intro w hw
        obtain rfl := Option.some.inj hw
        exact le_rfl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact h
  | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
  | pathProbeRequested _ _ _ | closeRequested _ => exact h

/-- The effective window `(sndState a p).effWnd` never exceeds the adopted raw window `w.2.2`
in `(sndState a p).wnd = some w`. -/
theorem sndState_effWnd_le_wnd (a : Agreed) (p : List Event) :
    ∀ w, (sndState a p).wnd = some w → (sndState a p).effWnd ≤ w.2.2 := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      (∀ w, st.wnd = some w → st.effWnd ≤ w.2.2) →
      ∀ w, (xs.foldl (sndStep a) st).wnd = some w → (xs.foldl (sndStep a) st).effWnd ≤ w.2.2 := by
    intro xs; induction xs with
    | nil => intro st hst; exact hst
    | cons pe rest ih =>
      intro st hst
      simp only [List.foldl_cons]
      exact ih (sndStep a st pe) (sndStep_effWnd_le_wnd a st pe hst)
  unfold sndState
  exact hfold (withPrefix p) SndState.init (fun _ hw => by cases hw)

#print axioms sndState_effWnd_le_wnd
theorem sndState_wnd_isSome_of_synAcked (a : Agreed) (p : List Event)
    (h : (sndState a p).synAcked = true) :
    (sndState a p).wnd.isSome = true := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      (st.synAcked = true → st.wnd.isSome = true) →
      (xs.foldl (sndStep a) st).synAcked = true → (xs.foldl (sndStep a) st).wnd.isSome = true := by
    intro xs; induction xs with
    | nil => intro st hst; exact hst
    | cons pe rest ih =>
      intro st hst
      simp only [List.foldl_cons]
      exact ih (sndStep a st pe) (sndStep_synAcked_imp_wnd a st pe hst)
  unfold sndState at h ⊢
  exact hfold (withPrefix p) SndState.init (fun h0 => by cases h0) h

end TcpLayerTopTimersRtoRfc

namespace TcpLayerTopCloseRowEnd

open TcpLayerTopInv

/-- Our SYN is not acknowledged while none was sent. -/
theorem synAcked_of_iss_none (a : Agreed) (p : List Event) :
    (sndState a p).iss = none → (sndState a p).synAcked = false := by
  induction p using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton p e ih =>
    have step : sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) := by
      unfold sndState
      rw [withPrefix_snoc_inv, List.foldl_append]
      rfl
    rw [step]
    intro none_
    cases before : (sndState a p).iss with
    | none =>
      have old := ih before
      unfold sndStep at none_ ⊢
      cases e with
      | sent x =>
        dsimp only at none_ ⊢
        split at none_ <;> rename_i form
        · simp_all
        · by_cases syn : x.seg.isSyn = true <;> simp_all
      | received r => dsimp only; split <;> simp_all
      | _ => simp_all
    | some iss =>
      exfalso
      unfold sndStep at none_
      cases e with
      | sent x =>
        dsimp only at none_
        split at none_
        · simp_all
        · split at none_ <;> simp_all
      | received r =>
        dsimp only at none_
        split at none_
        · simp_all
        · split at none_ <;> simp_all
      | _ => simp_all


end TcpLayerTopCloseRowEnd
