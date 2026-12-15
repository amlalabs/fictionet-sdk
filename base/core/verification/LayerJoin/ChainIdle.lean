module
public import LayerJoin.Reach
@[expose] public section

open Aeneas Aeneas.Std Result fictionet_core

namespace Machines.Calls

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}

/-- A no-offer lower prepare advances just the lower state and carries its
internal deferrals into the chain history. The upper state, its history and
the outer reservation are framed by the original chain. -/
theorem chain_lower_prepare_none
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api : Api L Q A} {bound : Nat} {back : Rf → Bl → Prop}
    {backMid : Ur → Ab → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {inside : L → U64 → Prop} {arrivalOk : Bl → Prop}
    (lawful : Lawful lo api bound back backMid lowerInv sizedMid sizedDown okT inside arrivalOk)
    {state : layer.Chain L U Rq' Rq N} {tick : U64} {lower : L}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv state history)
    (idle : lo.LayerInst.prepare state.lower tick = ok (none, lower)) :
    ∃ nextHistory, GrownOnly (inside state.lower tick) (callTime tick) history nextHistory ∧
      ChainInv lo up lowerInv upperInv { state with lower } nextHistory := by
  obtain ⟨lowerHistory, upperHistory, loInv, upInv, linked, belowsEq, cameEq, downsEq,
    outsEq, abovesEq, losts, deferrals⟩ := inv
  obtain ⟨offer, written, _, prepared, grown, kept, _⟩ := lawful.prepare tick timeOk loInv
  rw [idle] at prepared
  simp only [ok.injEq, Prod.mk.injEq] at prepared
  obtain ⟨rfl, rfl⟩ := prepared
  obtain ⟨nextHistory, grownChain, linked, belowsEq, cameEq, downsEq, outsEq, abovesEq,
    losts, deferrals⟩ :=
    chain_grown grown (GrownOnly.refl (P := False) (now := callTime tick) upperHistory)
      linked belowsEq cameEq downsEq outsEq abovesEq losts deferrals
  exact ⟨nextHistory, grownChain.mono (fun reason => reason.resolve_right id),
    _, _, kept, upInv, linked, belowsEq, cameEq, downsEq, outsEq, abovesEq, losts, deferrals⟩

/-- Lower scheduler operations that returned no output at the given tick. -/
inductive IdleLowerCall where
  | prepare (tick : U64)
  | pull (tick : U64)

/-- A chain can replay a recorded idle lower step at its actual clock.
The original API remains available with its original call behavior. -/
def chainIdleApi {K : Type}
    (lower : layer.Takes L Bl Ab Rf Ur Rq Rd N K)
    (api : Api (layer.Chain L U Rq' Rq N) Q A) :
    Api (layer.Chain L U Rq' Rq N) (Sum Q IdleLowerCall) (Sum A Bool) where
  admits state request := match request with
    | .inl q => api.admits state q
    | .inr (.prepare tick) => ∃ s, lower.LayerInst.prepare state.lower tick = ok (none, s)
    | .inr (.pull tick) => ∃ s, lower.pull state.lower tick = ok (.Nothing, s)
  call state now request := match request with
    | .inl q => do
      let (answer, next) ← api.call state now q
      ok (.inl answer, next)
    | .inr (.prepare tick) =>
      if tick = now then do
        let (offer, prepared) ← lower.LayerInst.prepare state.lower tick
        match offer with
        | none => ok (.inr true, { state with lower := prepared })
        | some _ => ok (.inr false, state)
      else ok (.inr false, state)
    | .inr (.pull tick) =>
      if tick = now then do
        let (report, written) ← lower.pull state.lower tick
        match report with
        | .Nothing => ok (.inr true, { state with lower := written })
        | .Up _ => ok (.inr false, state)
        | .Taken => ok (.inr false, state)
      else ok (.inr false, state)

theorem chainIdleApi.call_idle {K : Type}
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N K}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state : layer.Chain L U Rq' Rq N} {lower : L} {tick : U64}
    (idle : lo.LayerInst.prepare state.lower tick = ok (none, lower)) :
    (chainIdleApi lo api).call state tick (.inr (.prepare tick)) =
      ok (.inr true, { state with lower }) := by
  simp [chainIdleApi, idle]

theorem chainIdleApi.call_idle_pull {K : Type}
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N K}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state : layer.Chain L U Rq' Rq N} {lower : L} {tick : U64}
    (idle : lo.pull state.lower tick = ok (.Nothing, lower)) :
    (chainIdleApi lo api).call state tick (.inr (.pull tick)) =
      ok (.inr true, { state with lower }) := by
  simp [chainIdleApi, idle]

private theorem chain_lower_pull_none
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api : Api L Q A} {bound : Nat} {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {inside : L → U64 → Prop} {arrivalOk : Bl → Prop}
    (lawful : Lawful lo api bound back backMid lowerInv sizedMid sizedDown okT inside arrivalOk)
    {state : layer.Chain L U Rq' Rq N} {tick : U64} {lower : L}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv state history)
    (idle : lo.pull state.lower tick = ok (.Nothing, lower)) :
    ChainInv lo up lowerInv upperInv { state with lower } history := by
  obtain ⟨h1, h2, related, frame⟩ := inv
  obtain ⟨report, written, pull, kept⟩ := lawful.pull tick timeOk related
  rw [idle] at pull
  simp only [ok.injEq, Prod.mk.injEq] at pull
  obtain ⟨rfl, rfl⟩ := pull
  exact ⟨h1, h2, by simpa only [pulled, List.append_nil] using kept, frame⟩

variable {K : Type}

/-- Existing chains still replay their original traces when the idle
operation is available. -/
theorem Reach.withIdleLower
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {chain : layer.Takes (layer.Chain L U Rq' Rq N) Bl Ab' Rf Ur' Rq' Rd N K}
    {api : Api (layer.Chain L U Rq' Rq N) Q' A'} {backUp : Ur' → Ab' → Prop}
    {sized : Rq' → Nat → Prop} {initial final : layer.Chain L U Rq' Rq N}
    (run : Reach chain api backUp initial sized final) :
    Reach chain (chainIdleApi lo api) backUp initial sized final := by
  refine run.oneCall (P := Reach chain (chainIdleApi lo api) backUp initial sized) .start ?_
  intro before after tick kind reached step
  cases step with
  | arrive e neq => exact .arrive reached e neq
  | refused arrive backs refuse => exact .refused reached arrive backs refuse
  | release arrive release => exact .release reached arrive release
  | heldRefused arrive held backs refuse release =>
    exact .heldRefused reached arrive held backs refuse release
  | @call _ request answer admitted returned =>
    refine .call (now := tick) (q := .inl request) (x := .inl answer) reached admitted ?_
    simp [chainIdleApi, returned]
  | pull e => exact .pull reached e
  | pulledRefused pull backs refuse => exact .pulledRefused reached pull backs refuse
  | want e => exact .want reached e
  | prepare e => exact .prepare reached e
  | emit prepare len emit => exact .emit reached prepare len emit
  | unsent prepare unsent => exact .unsent reached prepare unsent
  | deferred prepare defer => exact .deferred reached prepare defer
  | wrap header len sized wrap => exact .wrap reached header len sized wrap

/-- Replay the original calls through their original history laws. Empty
lower operations have no transport event. A lower prepare can still record
an internal deferral. -/
theorem chain_idle_reach
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {chain : layer.Takes (layer.Chain L U Rq' Rq N) Bl Ab' Rf Ur' Rq' Rd N K}
    {baseApi : Api (layer.Chain L U Rq' Rq N) Q' A'}
    {lowerApi : Api L Q A} {lowerBound chainBound : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedMid : Rq → Nat → Prop} {sizedUp : Rq' → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {lowerInside : L → U64 → Prop}
    {chainInside : layer.Chain L U Rq' Rq N → U64 → Prop}
    (lowerLaws : Lawful lo lowerApi lowerBound back backMid lowerInv sizedMid sizedDown
      (fun _ => True) lowerInside)
    (chainLaws : Lawful chain baseApi chainBound back backUp (ChainInv lo up lowerInv upperInv)
      sizedUp sizedDown (fun _ => True) chainInside)
    (answers : Answers chain backUp (ChainInv lo up lowerInv upperInv))
    {initial final : layer.Chain L U Rq' Rq N}
    (run : Reach chain (chainIdleApi lo baseApi) backUp initial sizedUp final)
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (start : ChainInv lo up lowerInv upperInv initial history) :
    ∃ nextHistory, ChainInv lo up lowerInv upperInv final nextHistory := by
  refine run.oneCall (P := fun state => ∃ h, ChainInv lo up lowerInv upperInv state h)
    ⟨history, start⟩ ?_
  intro before after now kind witnessed step
  obtain ⟨h, inv⟩ := witnessed
  have keep {k} (ordinary : OneCall chain baseApi backUp sizedUp now before after k) :
      ∃ h', ChainInv lo up lowerInv upperInv after h' :=
    let ⟨h', _, _, kept⟩ := chainLaws.oneCall answers trivial ordinary inv
    ⟨h', kept⟩
  cases step with
  | @call _ request answer admitted returned =>
    cases request with
    | inl q =>
      change baseApi.admits before q at admitted
      change (do
        let (value, state) ← baseApi.call before now q
        ok (Sum.inl value, state)) = ok (answer, after) at returned
      obtain ⟨value, state, called, kept⟩ := chainLaws.call now trivial q admitted inv
      rw [called, bind_ok] at returned
      change ok ((Sum.inl value : Sum A' Bool), state) = ok (answer, after) at returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      exact ⟨_, returned.2 ▸ kept⟩
    | inr lowerRequest =>
      cases lowerRequest with
      | prepare tick =>
        obtain ⟨lower, idle⟩ := admitted
        by_cases current : tick = now
        · subst tick
          have eq := (chainIdleApi.call_idle idle).symm.trans returned
          simp only [ok.injEq, Prod.mk.injEq] at eq
          obtain ⟨_, rfl⟩ := eq
          obtain ⟨h', _, kept⟩ := chain_lower_prepare_none lowerLaws trivial inv idle
          exact ⟨h', kept⟩
        · simp [chainIdleApi, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
      | pull tick =>
        obtain ⟨lower, idle⟩ := admitted
        by_cases current : tick = now
        · subst tick
          have eq := (chainIdleApi.call_idle_pull idle).symm.trans returned
          simp only [ok.injEq, Prod.mk.injEq] at eq
          obtain ⟨_, rfl⟩ := eq
          exact ⟨h, chain_lower_pull_none lowerLaws trivial inv idle⟩
        · simp [chainIdleApi, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
  | arrive e neq => exact keep (.arrive e neq)
  | refused arrive backs refuse => exact keep (.refused arrive backs refuse)
  | release arrive release => exact keep (.release arrive release)
  | heldRefused arrive held backs refuse release =>
    exact keep (.heldRefused arrive held backs refuse release)
  | pull e => exact keep (.pull e)
  | pulledRefused pull backs refuse => exact keep (.pulledRefused pull backs refuse)
  | want e => exact keep (.want e)
  | prepare e => exact keep (.prepare e)
  | emit prepare len emit => exact keep (.emit prepare len emit)
  | unsent prepare unsent => exact keep (.unsent prepare unsent)
  | deferred prepare defer => exact keep (.deferred prepare defer)
  | wrap header len sized wrap => exact keep (.wrap header len sized wrap)

#print axioms chain_lower_prepare_none
#print axioms Reach.withIdleLower
#print axioms chain_idle_reach

end Machines.Calls
