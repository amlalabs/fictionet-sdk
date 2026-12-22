module
public import LayerJoin.Reach
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_prepare
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_wake
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTakes_pull
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable_prepare
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable_wake
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither_pull
import all FictionetCore.Groups.layer_prepare_lower
import all FictionetCore.Groups.layer_prepare_through
import all FictionetCore.Groups.layer_pull_through
import all FictionetCore.Groups.layer_pulled_up
@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section Whole

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ N : Type}
variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}
variable {A₀ B₀ Ab₁ Ab₂ Rq₁ Rq₂ Rf' Ur₁ Ur₂ Q₃ X₃ Q₄ X₄ KA KB : Type}
variable {L₂ Ab' Rq₀ Q₂ A₂ KL₂ : Type}

/-! ## Compositional liveness: wake deadlines, quiet `Finished`, and `pull` progress -/

/-- A chain's `wake` is the minimum of its two layers' wakes, so it wakes
strictly before every unrecoverable deadline of EITHER layer's RFC spec. -/
theorem chain_wake_deadlines {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {api₁ : Api L Q A} {api₂ : Api U Q' A'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A' N) (Asked Rq' Ur' Q') (Item Rq Ur)}
    {b₁ b₂ : Nat} {back : Rf → Bl → Prop} {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : U → List E₂ → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {szU : Rq' → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop}
    (m₁ : MeetsRfc lo api₁ r₁ rd₁ b₁ back backM Rel₁ szM szD)
    (m₂ : MeetsRfc up api₂ r₂ rd₂ b₂ backM backU Rel₂ szU szM)
    {Lesson : Type} {t : layer.Told L Lesson} {rx : layer.Learns U Lesson}
    {s : layer.Chain L U Rq' Rq N}
    {l₁ h₁ l₂ h₂} (rel₁ : Rel₁ s.lower l₁ h₁) (rel₂ : Rel₂ s.upper l₂ h₂) :
    ∃ w : U64, (chainT up lo t rx).LayerInst.wake s = ok w ∧
      (r₁.Recoverable l₁ (r₁.latest l₁) → ∀ t, ¬ r₁.Recoverable l₁ t → w.val ≠ U64.max ∧ w.val < t) ∧
      (r₂.Recoverable l₂ (r₂.latest l₂) → ∀ t, ¬ r₂.Recoverable l₂ t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨w₁, e₁, hw₁⟩ := m₁.wake rel₁
  obtain ⟨w₂, e₂, hw₂⟩ := m₂.wake rel₂
  have hb₁ : w₁.val ≤ U64.max := by have := w₁.hmax; simp [U64.max, U64.numBits] at *; omega
  have hb₂ : w₂.val ≤ U64.max := by have := w₂.hmax; simp [U64.max, U64.numBits] at *; omega
  by_cases c : w₁.val < w₂.val
  · refine ⟨w₁, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c], hw₁, ?_⟩
    intro hr t hnr
    obtain ⟨hne, hlt⟩ := hw₂ hr t hnr
    exact ⟨by omega, by omega⟩
  · refine ⟨w₂, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c], ?_, hw₂⟩
    intro hr t hnr
    obtain ⟨hne, hlt⟩ := hw₁ hr t hnr
    exact ⟨by omega, by omega⟩

/-- A pair's `wake` is the minimum of its two layers' wakes, so it wakes
strictly before every unrecoverable deadline of EITHER layer's RFC spec. -/
theorem pair_wake_deadlines
    {la : layer.Takes A₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA}
    {lb : layer.Takes B₀ Ab Ab₂ Rf' Ur₂ Rq₂ Rq N KB}
    {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄} {num : layer.Routed Ab}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {b₃ b₄ : Nat} {backT : Rf' → Ab → Prop} {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {szM : Rq → Nat → Prop}
    (m₃ : MeetsRfc la a₃ r₃ rd₃ b₃ backT u₃ Rel₃ sz₃ szM)
    (m₄ : MeetsRfc lb a₄ r₄ rd₄ b₄ backT u₄ Rel₄ sz₄ szM)
    {s : layer.Pair A₀ B₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA Ab₂ Ur₂ Rq₂ Rq N KB Rq₂}
    {l₃ h₃ l₄ h₄} (rel₃ : Rel₃ s.first l₃ h₃) (rel₄ : Rel₄ s.second l₄ h₄) :
    ∃ w : U64, (pairT num lb la).LayerInst.wake s = ok w ∧
      (r₃.Recoverable l₃ (r₃.latest l₃) → ∀ t, ¬ r₃.Recoverable l₃ t → w.val ≠ U64.max ∧ w.val < t) ∧
      (r₄.Recoverable l₄ (r₄.latest l₄) → ∀ t, ¬ r₄.Recoverable l₄ t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨w₁, e₁, hw₁⟩ := m₃.wake rel₃
  obtain ⟨w₂, e₂, hw₂⟩ := m₄.wake rel₄
  have hb₁ : w₁.val ≤ U64.max := by have := w₁.hmax; simp [U64.max, U64.numBits] at *; omega
  have hb₂ : w₂.val ≤ U64.max := by have := w₂.hmax; simp [U64.max, U64.numBits] at *; omega
  by_cases c : w₁.val < w₂.val
  · refine ⟨w₁, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c], hw₁, ?_⟩
    intro hr t hnr
    obtain ⟨hne, hlt⟩ := hw₂ hr t hnr
    exact ⟨by omega, by omega⟩
  · refine ⟨w₂, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c], ?_, hw₂⟩
    intro hr t hnr
    obtain ⟨hne, hlt⟩ := hw₁ hr t hnr
    exact ⟨by omega, by omega⟩

/-- A quiet pair (`prepare = none`, `wake = U64.max`, `pull = .Nothing`)
finishes BOTH layers' RFC logs (whenever each is recoverable). -/
theorem pair_quiet_finished
    {la : layer.Takes A₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA}
    {lb : layer.Takes B₀ Ab Ab₂ Rf' Ur₂ Rq₂ Rq N KB}
    {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄} {num : layer.Routed Ab}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {b₃ b₄ : Nat} {backT : Rf' → Ab → Prop} {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {szM : Rq → Nat → Prop}
    (m₃ : MeetsRfc la a₃ r₃ rd₃ b₃ backT u₃ Rel₃ sz₃ szM)
    (m₄ : MeetsRfc lb a₄ r₄ rd₄ b₄ backT u₄ Rel₄ sz₄ szM)
    {s s' s'' : layer.Pair A₀ B₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA Ab₂ Ur₂ Rq₂ Rq N KB Rq₂}
    {now w : U64} {l₃ h₃ l₄ h₄} (rel₃ : Rel₃ s.first l₃ h₃) (rel₄ : Rel₄ s.second l₄ h₄)
    (hprep : (pairT num lb la).LayerInst.prepare s now = ok (none, s'))
    (hwake : (pairT num lb la).LayerInst.wake s' = ok w) (hmax : w.val = U64.max)
    (hpull : (pairT num lb la).pull s' now = ok (.Nothing, s'')) :
    ∃ es₃ es₄, Rel₃ s'.first (l₃ ++ es₃) h₃ ∧ Rel₄ s'.second (l₄ ++ es₄) h₄ ∧
      (r₃.Recoverable (l₃ ++ es₃) (r₃.latest (l₃ ++ es₃)) → r₃.Finished (l₃ ++ es₃)) ∧
      (r₄.Recoverable (l₄ ++ es₄) (r₄.latest (l₄ ++ es₄)) → r₄.Finished (l₄ ++ es₄)) := by
  obtain ⟨o₃, s₃', es₃, ep₃, r₃', -, -, hn₃⟩ := m₃.prepare now rel₃
  obtain ⟨o₄, s₄', es₄, ep₄, r₄', -, -, hn₄⟩ := m₄.prepare now rel₄
  have hparts : o₃ = none ∧ o₄ = none ∧ s'.first = s₃' ∧ s'.second = s₄' := by
    cases ht : s.turn <;>
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare,
        ht, ep₃, ep₄] at hprep
    · cases o₃ with
      | some _ => simp at hprep
      | none =>
        cases o₄ with
        | some _ => simp at hprep
        | none => simp at hprep; obtain ⟨rfl⟩ := hprep; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases o₄ with
      | some _ => simp at hprep
      | none =>
        cases o₃ with
        | some _ => simp at hprep
        | none => simp at hprep; obtain ⟨rfl⟩ := hprep; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, hf, hs⟩ := hparts
  obtain ⟨w₃, ew₃, -⟩ := m₃.wake r₃'
  obtain ⟨w₄, ew₄, -⟩ := m₄.wake r₄'
  have hwboth : w₃.val = U64.max ∧ w₄.val = U64.max := by
    have hb₃ : w₃.val ≤ U64.max := by have := w₃.hmax; simp [U64.max, U64.numBits] at *; omega
    have hb₄ : w₄.val ≤ U64.max := by have := w₄.hmax; simp [U64.max, U64.numBits] at *; omega
    simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
      hf, hs, ew₃, ew₄] at hwake
    by_cases c : w₃.val < w₄.val
    · simp [c] at hwake; subst hwake; omega
    · simp [c] at hwake; subst hwake; omega
  obtain ⟨p₃, t₃, -, epu₃, -⟩ := m₃.pull now r₃'
  obtain ⟨p₄, t₄, -, epu₄, -⟩ := m₄.pull now r₄'
  have hpboth : p₃ = .Nothing ∧ p₄ = .Nothing := by
    simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull,
      hf, hs, epu₃] at hpull
    cases p₃ with
    | Up _ => simp at hpull
    | Taken => simp at hpull
    | Nothing =>
      simp only [epu₄] at hpull
      cases p₄ with
      | Up _ => simp at hpull
      | Taken => simp at hpull
      | Nothing => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hpboth
  refine ⟨es₃, es₄, hf ▸ r₃', hs ▸ r₄', ?_, ?_⟩
  · exact ((hn₃ rfl).2 ⟨t₃, epu₃⟩).2 w₃ ew₃ hwboth.1
  · exact ((hn₄ rfl).2 ⟨t₄, epu₄⟩).2 w₄ ew₄ hwboth.2

/-- A pair preserves well-founded `pull = .Taken` progress from its two layers,
directly from `MeetsRfc.progress` with no extra hypotheses. -/
theorem pair_pull_progress
    {la : layer.Takes A₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA}
    {lb : layer.Takes B₀ Ab Ab₂ Rf' Ur₂ Rq₂ Rq N KB}
    {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄} {num : layer.Routed Ab}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {b₃ b₄ : Nat} {backT : Rf' → Ab → Prop} {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {szM : Rq → Nat → Prop}
    (m₃ : MeetsRfc la a₃ r₃ rd₃ b₃ backT u₃ Rel₃ sz₃ szM)
    (m₄ : MeetsRfc lb a₄ r₄ rd₄ b₄ backT u₄ Rel₄ sz₄ szM) :
    ∃ rank : layer.Pair A₀ B₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA Ab₂ Ur₂ Rq₂ Rq N KB Rq₂ → Nat,
      ∀ {s s'} (now : U64) {l₃ h₃ l₄ h₄}, Rel₃ s.first l₃ h₃ → Rel₄ s.second l₄ h₄ →
        (pairT num lb la).pull s now = ok (.Taken, s') → rank s' < rank s := by
  obtain ⟨rk₃, -, hrk₃_t, hrk₃_n, -, -, -, -⟩ := m₃.progress
  obtain ⟨rk₄, -, hrk₄_t, -, -, -, -, -⟩ := m₄.progress
  refine ⟨fun s => rk₃ s.first + rk₄ s.second, fun {s s'} now {l₃ h₃ l₄ h₄} rel₃ rel₄ ep => ?_⟩
  obtain ⟨p₃, t₃, -, ep₃, -⟩ := m₃.pull now rel₃
  simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull,
    ep₃] at ep
  cases p₃ with
  | Up _ => simp at ep
  | Taken =>
    simp at ep; subst ep
    have hlt := hrk₃_t now t₃ rel₃ ep₃
    dsimp only; omega
  | Nothing =>
    obtain ⟨p₄, t₄, -, ep₄, -⟩ := m₄.pull now rel₄
    simp only [ep₄] at ep
    cases p₄ with
    | Up _ => simp at ep
    | Taken =>
      simp at ep; subst ep
      have hle := hrk₃_n now t₃ rel₃ ep₃
      have hlt := hrk₄_t now t₄ rel₄ ep₄
      dsimp only; omega
    | Nothing => simp at ep

/-- A quiescent chain whose combined `prepare` returns `none`, whose combined
`wake` is `U64.max`, and whose combined `pull` returns `.Nothing` finishes
BOTH layers' RFC logs (whenever each is recoverable), provided `prepare_through`
did not just drop an unsendable upper unit via `Sending::Never` without
re-polling `upper` (a known single-step limitation of `base/core/src/layer.rs:461-464`).
Both `lower.prepare = none` and the `Sending::Later` branch are handled
automatically without extra hypotheses. -/
theorem chain_quiet_finished {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {api₁ : Api L Q A} {api₂ : Api U Q' A'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A' N) (Asked Rq' Ur' Q') (Item Rq Ur)}
    {b₁ b₂ : Nat} {back : Rf → Bl → Prop} {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : U → List E₂ → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {szU : Rq' → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop}
    (m₁ : MeetsRfc lo api₁ r₁ rd₁ b₁ back backM Rel₁ szM szD)
    (m₂ : MeetsRfc up api₂ r₂ rd₂ b₂ backM backU Rel₂ szU szM)
    (retries : JoinCalls lo.LayerInst up.LayerInst (fun s h => ∃ l, Rel₂ s l h))
    (res : JoinResolution lo up (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      (fun _ => True))
    (hread : ∀ l q o l', lo.LayerInst.resolving_v6 l q = ok (o, l') → l' = l)
    {Lesson : Type} {t : layer.Told L Lesson} {rx : layer.Learns U Lesson}
    {s s' s'' : layer.Chain L U Rq' Rq N}
    {now w : U64} {l₁ h₁ l₂ h₂}
    (rel₁ : Rel₁ s.lower l₁ h₁) (rel₂ : Rel₂ s.upper l₂ h₂)
    (hprep : (chainT up lo t rx).LayerInst.prepare s now = ok (none, s'))
    (hwake : (chainT up lo t rx).LayerInst.wake s' = ok w) (hmax : w.val = U64.max)
    (hpull : (chainT up lo t rx).pull s' now = ok (.Nothing, s''))
    (hnoNever : ∀ s₁ unit s₂, lo.LayerInst.prepare s.lower now = ok (none, s₁) →
      up.LayerInst.prepare s.upper now = ok (some unit, s₂) →
      ∀ f prepared, lo.LayerInst.header s₁ unit.requested ≠ ok (.Never f, prepared)) :
    ∃ es₁ es₂, Rel₁ s'.lower (l₁ ++ es₁) h₁ ∧ Rel₂ s'.upper (l₂ ++ es₂) h₂ ∧
      (r₁.Recoverable (l₁ ++ es₁) (r₁.latest (l₁ ++ es₁)) → r₁.Finished (l₁ ++ es₁)) ∧
      (r₂.Recoverable (l₂ ++ es₂) (r₂.latest (l₂ ++ es₂)) → r₂.Finished (l₂ ++ es₂)) := by
  obtain ⟨o₁, t₁, es₁, ep₁, r₁', -, -, hn₁⟩ := m₁.prepare now rel₁
  have prepared := hprep
  simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁] at hprep
  cases o₁ with
  | some own => simp at hprep
  | none =>
    obtain ⟨o₂, t₂, es₂, ep₂, r₂', -, hs₂, hn₂⟩ := m₂.prepare now rel₂
    simp [ep₂] at hprep
    cases o₂ with
    | some unit =>
      obtain ⟨-, hszU, -, -, -, t₂d, es₂d, ed₂, r₂d, -, -⟩ := hs₂ unit rfl
      obtain ⟨so, prepared₁, ehd, r₁p, _, -, hlater, -⟩ := m₁.header unit.requested r₁'
      cases so with
      | Now outer =>
        simp [ehd] at hprep
        cases hadd : outer.len + unit.len with
        | ret en => simp [hadd] at hprep; split at hprep <;> simp at hprep
        | vis _ _ => simp [hadd] at hprep
        | div => simp [hadd] at hprep
      | Never f => exact absurd ehd (hnoNever t₁ unit t₂ ep₁ ep₂ f prepared₁)
      | Later =>
        obtain ⟨t₁w, esw, ewant, r₁w, -, -⟩ := m₁.want now unit.requested r₁p
        obtain ⟨o, l₂', eres, -⟩ := res.resolving unit.requested ⟨_, r₁w⟩
        obtain rfl : t₁w = l₂' := (hread _ _ _ _ eres).symm
        obtain ⟨uw, u₂, hsw, hg, hh, hi⟩ : ∃ uw u₂, (match o with
            | none => ok t₂
            | some tk => up.LayerInst.waiting_for_v6 t₂ tk) = ok uw ∧
            up.LayerInst.deferred uw now = ok u₂ ∧ ∃ hh, ∃ l, Rel₂ u₂ l hh := by
          cases o with
          | none => exact ⟨t₂, t₂d, rfl, ed₂, _, _, r₂d.1⟩
          | some tk =>
            obtain ⟨w, d, ew, ed, idd⟩ := res.waiting (hd := unit) tk ⟨_, r₁w⟩ eres ed₂ ⟨_, r₂d.1⟩ ⟨_, rel₂⟩ ep₂ ⟨_, r₂'⟩
            exact ⟨w, d, ew, ed, _, idd⟩
        obtain ⟨o₁', t₁', es₁', ep₁', r₁'', -, -, -⟩ := m₁.prepare now r₁w
        obtain ⟨w₀, we₀, -⟩ := m₁.wake r₁w
        obtain ⟨_, er⟩ := retries.want ewant we₀
        obtain ⟨w₃, we₃, -⟩ := m₁.wake r₁''
        have ready : ∃ p, layer.prepare_lower lo.LayerInst t₁w s.pending now =
            ok (o₁',t₁',p) := by
          cases o₁' with
          | none => exact ⟨.Nothing,by simp [layer.prepare_lower,ep₁']⟩
          | some x => exact ⟨.Lower,by simp [layer.prepare_lower,ep₁']⟩
        obtain ⟨p,prep⟩ := ready
        obtain ⟨v,run,log,j⟩ := retries.later ep₁ ep₂ ehd er hsw eres prep we₃ hg hi
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare,run] at prepared
        obtain ⟨rfl,rfl⟩ := prepared
        have hbusy := (hlater rfl now t₁w ewant (Or.inl ⟨s.lower, ep₁⟩)).2 t₁' ep₁'
        obtain ⟨w₁, ew₁, hne⟩ := hbusy
        obtain ⟨w₂, ew₂, -⟩ := m₂.wake j
        have hb₁ : w₁.val ≤ U64.max := by have := w₁.hmax; simp [U64.max, U64.numBits] at *; omega
        have hb₂ : w₂.val ≤ U64.max := by have := w₂.hmax; simp [U64.max, U64.numBits] at *; omega
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, ew₁, ew₂] at hwake
        by_cases c : w₁.val < w₂.val
        · simp [c] at hwake; subst hwake; exact absurd hmax hne
        · simp [c] at hwake; subst hwake; omega
    | none =>
      simp at hprep
      obtain ⟨-, rfl⟩ := hprep
      obtain ⟨w₁, ew₁, -⟩ := m₁.wake r₁'
      obtain ⟨w₂, ew₂, -⟩ := m₂.wake r₂'
      have hwboth : w₁.val = U64.max ∧ w₂.val = U64.max := by
        have hb₁ : w₁.val ≤ U64.max := by have := w₁.hmax; simp [U64.max, U64.numBits] at *; omega
        have hb₂ : w₂.val ≤ U64.max := by have := w₂.hmax; simp [U64.max, U64.numBits] at *; omega
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, ew₁, ew₂] at hwake
        by_cases c : w₁.val < w₂.val
        · simp [c] at hwake; subst hwake; omega
        · simp [c] at hwake; subst hwake; omega
      obtain ⟨p₁, u₁, -, epu₁, -⟩ := m₁.pull now r₁'
      obtain ⟨p₂, u₂, -, epu₂, -⟩ := m₂.pull now r₂'
      have hpboth : p₁ = .Nothing ∧ p₂ = .Nothing := by
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, epu₁] at hpull
        cases p₁ with
        | Up x =>
          obtain ⟨a₂, s₂', ea₂, hb₂, h2⟩ := m₂.lawful.arrive now trivial x trivial ⟨_, r₂'⟩
          simp [layer.pulled_up, ea₂] at hpull
          cases a₂ with
          | Done =>
            cases et : layer.teach rx t u₁ s₂' now <;> simp [et] at hpull
            rename_i pair
            cases pair
            simp at hpull
          | Up _ =>
            cases et : layer.teach rx t u₁ s₂' now <;> simp [et] at hpull
            rename_i pair
            cases pair
            simp at hpull
          | Held =>
            rcases h2 with ⟨_, _, hk₂⟩ | ⟨c, _⟩
            · obtain ⟨s₂'', er₂, -⟩ := (hk₂ rfl).drop
              cases et : layer.teach rx t u₁ s₂'' now <;> simp [er₂, et] at hpull
              rename_i pair
              cases pair
              simp at hpull
            · cases c
          | Refused why =>
            obtain ⟨u₁', er₁, -⟩ := m₁.answers.pulled now trivial x why ⟨_, r₁'⟩ epu₁ hb₂
            cases et : layer.teach rx t u₁' s₂' now <;> simp [er₁, et] at hpull
            rename_i pair
            cases pair
            simp at hpull
        | Taken =>
          cases read : lo.LayerInst.take_failed_v6 u₁ <;> simp [read] at hpull
          rename_i result
          obtain ⟨notice, _⟩ := result
          cases notice with
          | none =>
            obtain ⟨_, eu, -⟩ := m₂.lawful.unblocked ⟨_, r₂'⟩
            simp [eu] at hpull
          | some token =>
            cases report : up.LayerInst.failed_v6 t₂ now token <;> simp [report] at hpull
            rename_i upperWaiting
            cases unblocked : up.LayerInst.unblocked upperWaiting <;> simp [unblocked] at hpull
        | Nothing =>
          simp [epu₂] at hpull
          cases p₂ with
          | Up _ => simp at hpull
          | Taken => simp at hpull
          | Nothing => exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hpboth
      exact ⟨es₁, es₂, r₁', r₂', ((hn₁ rfl).2 ⟨u₁, epu₁⟩).2 w₁ ew₁ hwboth.1,
        ((hn₂ rfl).2 ⟨u₂, epu₂⟩).2 w₂ ew₂ hwboth.2⟩


end Whole

#print axioms chain_wake_deadlines
#print axioms pair_wake_deadlines
#print axioms pair_quiet_finished
#print axioms pair_pull_progress
#print axioms chain_quiet_finished

end Calls
end Machines
