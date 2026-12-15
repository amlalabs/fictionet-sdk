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

/-- A scheduled upper writeback that grows only its internal history
leaves the lower work and prior reservation in place. -/
theorem chain_upper_writeback
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {state : layer.Chain L U Rq' Rq N} {upper : U} {now : Nat} {reason : Prop}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (inv : ChainInv lo up lowerInv upperInv state history)
    (writeback : ∀ prior, upperInv state.upper prior →
      ∃ next, GrownOnly reason now prior next ∧ upperInv upper next) :
    ∃ nextHistory, GrownOnly reason now history nextHistory ∧
      ChainInv lo up lowerInv upperInv { state with upper } nextHistory := by
  obtain ⟨lowerHistory, upperHistory, loInv, upInv, linked, belowsEq, cameEq, downsEq,
    outsEq, abovesEq, losts, deferrals⟩ := inv
  obtain ⟨next, grown, kept⟩ := writeback upperHistory upInv
  obtain ⟨nextHistory, grownChain, linked, belowsEq, cameEq, downsEq, outsEq, abovesEq,
    losts, deferrals⟩ :=
    chain_grown (GrownOnly.refl (P := False) (now := now) lowerHistory) grown
      linked belowsEq cameEq downsEq outsEq abovesEq losts deferrals
  exact ⟨nextHistory, grownChain.mono (fun why => why.resolve_left id),
    lowerHistory, next, loInv, kept, linked, belowsEq, cameEq, downsEq,
    outsEq, abovesEq, losts, deferrals⟩

/-- Scheduler operations performed separately from the ordinary chain calls. -/
inductive ChainScheduleCall where
  | prepare (tick : U64)
  | pull (tick : U64)
  | failedPull (tick : U64)
  | unblock

/-- Replay the recorded scheduler operations at their actual clocks. The
resolution failure and the following unblocking can enclose report reads. -/
def chainScheduleApi
    (lower : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (upper : layer.Layer U Rq' Rq N)
    (api : Api (layer.Chain L U Rq' Rq N) Q A) :
    Api (layer.Chain L U Rq' Rq N) (Sum Q ChainScheduleCall) (Sum A Bool) where
  admits state request := match request with
    | .inl q => api.admits state q
    | .inr (.prepare tick) => ∃ s, lower.LayerInst.prepare state.lower tick = ok (none, s)
    | .inr (.pull tick) => ∃ s, lower.pull state.lower tick = ok (.Nothing, s)
    | .inr (.failedPull tick) => ∃ middle hop next,
      lower.pull state.lower tick = ok (.Taken, middle) ∧
      lower.LayerInst.take_failed_v6 middle = ok (some hop, next)
    | .inr .unblock => True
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
    | .inr (.failedPull tick) =>
      if tick = now then do
        let (report, middle) ← lower.pull state.lower tick
        match report with
        | .Taken =>
          let (notice, next) ← lower.LayerInst.take_failed_v6 middle
          match notice with
          | some hop =>
            let notified ← upper.failed_v6 state.upper tick hop
            ok (.inr true, { state with lower := next, upper := notified })
          | none => ok (.inr false, state)
        | .Nothing => ok (.inr false, state)
        | .Up _ => ok (.inr false, state)
      else ok (.inr false, state)
    | .inr .unblock => do
      let next ← upper.unblocked state.upper
      ok (.inr true, { state with upper := next })

theorem chainScheduleApi.call_idle {K : Type}
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N K}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state : layer.Chain L U Rq' Rq N} {lower : L} {tick : U64}
    (idle : lo.LayerInst.prepare state.lower tick = ok (none, lower)) :
    (chainScheduleApi lo up api).call state tick (.inr (.prepare tick)) =
      ok (.inr true, { state with lower }) := by
  simp [chainScheduleApi, idle]

theorem chainScheduleApi.call_idle_pull {K : Type}
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N K}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state : layer.Chain L U Rq' Rq N} {lower : L} {tick : U64}
    (idle : lo.pull state.lower tick = ok (.Nothing, lower)) :
    (chainScheduleApi lo up api).call state tick (.inr (.pull tick)) =
      ok (.inr true, { state with lower }) := by
  simp [chainScheduleApi, idle]

theorem chainScheduleApi.call_failed_pull
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state : layer.Chain L U Rq' Rq N}
    {middle lower : L} {upper : U} {tick hop : U64}
    (pull : lo.pull state.lower tick = ok (.Taken, middle))
    (read : lo.LayerInst.take_failed_v6 middle = ok (some hop, lower))
    (failed : up.failed_v6 state.upper tick hop = ok upper) :
    (chainScheduleApi lo up api).call state tick (.inr (.failedPull tick)) =
      ok (.inr true, { state with lower, upper }) := by
  simp [chainScheduleApi, pull, read, failed]

theorem chainScheduleApi.call_unblock
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state : layer.Chain L U Rq' Rq N} {upper : U} {tick : U64}
    (unblock : up.unblocked state.upper = ok upper) :
    (chainScheduleApi lo up api).call state tick (.inr .unblock) =
      ok (.inr true, { state with upper }) := by
  simp [chainScheduleApi, unblock]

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

private theorem chain_failed_pull
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api : Api L Q A} {bound : Nat} {back : Rf → Bl → Prop}
    {backMid : Ur → Ab → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {inside : L → U64 → Prop}
    (laws : Lawful lo api bound back backMid lowerInv sizedMid sizedDown (fun _ => True) inside)
    (res : JoinResolution lo up lowerInv upperInv (fun _ => True))
    {state : layer.Chain L U Rq' Rq N} {tick hop : U64} {middle lower : L}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (inv : ChainInv lo up lowerInv upperInv state history)
    (pull : lo.pull state.lower tick = ok (.Taken, middle))
    (read : lo.LayerInst.take_failed_v6 middle = ok (some hop, lower)) :
    ∃ upper, up.LayerInst.failed_v6 state.upper tick hop = ok upper ∧
      ChainInv lo up lowerInv upperInv { state with lower, upper } history := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨p, s, pulledEq, j₁⟩ := laws.pull tick trivial i₁
  rw [pull] at pulledEq
  simp only [ok.injEq, Prod.mk.injEq] at pulledEq
  obtain ⟨rfl, rfl⟩ := pulledEq
  obtain ⟨notice, l, readEq, il⟩ := res.takeFailed j₁
  rw [read] at readEq
  simp only [ok.injEq, Prod.mk.injEq] at readEq
  obtain ⟨rfl, rfl⟩ := readEq
  obtain ⟨upper, report, iu⟩ := res.failed hop j₁ read trivial i₂
  refine ⟨upper, report, _, _, il, iu,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, lk.up, lk.down, lk.failed,
    lk.waiting, eb, ev, ed, eu, ea, eh]

variable {K : Type}

/-- Existing chains still replay their original traces with the separate
scheduler operations available. -/
theorem Reach.withScheduleCalls
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {chain : layer.Takes (layer.Chain L U Rq' Rq N) Bl Ab' Rf Ur' Rq' Rd N K}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q' A'} {backUp : Ur' → Ab' → Prop}
    {sized : Rq' → Nat → Prop} {initial final : layer.Chain L U Rq' Rq N}
    (run : Reach chain api backUp initial sized final) :
    Reach chain (chainScheduleApi lo up api) backUp initial sized final := by
  refine run.oneCall (P := Reach chain (chainScheduleApi lo up api) backUp initial sized) .start ?_
  intro before after tick kind reached step
  cases step with
  | arrive e neq => exact .arrive reached e neq
  | refused arrive backs refuse => exact .refused reached arrive backs refuse
  | release arrive release => exact .release reached arrive release
  | heldRefused arrive held backs refuse release =>
    exact .heldRefused reached arrive held backs refuse release
  | @call _ request answer admitted returned =>
    refine .call (now := tick) (q := .inl request) (x := .inl answer) reached admitted ?_
    simp [chainScheduleApi, returned]
  | pull e => exact .pull reached e
  | pulledRefused pull backs refuse => exact .pulledRefused reached pull backs refuse
  | want e => exact .want reached e
  | prepare e => exact .prepare reached e
  | emit prepare len emit => exact .emit reached prepare len emit
  | unsent prepare unsent => exact .unsent reached prepare unsent
  | deferred prepare defer => exact .deferred reached prepare defer
  | wrap header len sized wrap => exact .wrap reached header len sized wrap

/-- Replay scheduler calls with the component history laws. The split
resolution call records the failure before any addressed report reads. -/
theorem chain_schedule_reach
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
    {upperApi : Api U Q' A'} {upperBound : Nat} {upperInside : U → U64 → Prop} {upperArrival : Ab → Prop}
    (upperLaws : Lawful up
      upperApi upperBound backMid backUp upperInv sizedUp sizedMid
      (fun _ => True) upperInside upperArrival)
    (res : JoinResolution lo up lowerInv upperInv (fun _ => True))
    (chainLaws : Lawful chain baseApi chainBound back backUp (ChainInv lo up lowerInv upperInv)
      sizedUp sizedDown (fun _ => True) chainInside)
    (answers : Answers chain backUp (ChainInv lo up lowerInv upperInv))
    {initial final : layer.Chain L U Rq' Rq N}
    (run : Reach chain (chainScheduleApi lo up.LayerInst baseApi) backUp initial sizedUp final)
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
          have eq := (chainScheduleApi.call_idle idle).symm.trans returned
          simp only [ok.injEq, Prod.mk.injEq] at eq
          obtain ⟨_, rfl⟩ := eq
          obtain ⟨h', _, kept⟩ := chain_lower_prepare_none lowerLaws trivial inv idle
          exact ⟨h', kept⟩
        · simp [chainScheduleApi, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
      | pull tick =>
        obtain ⟨lower, idle⟩ := admitted
        by_cases current : tick = now
        · subst tick
          have eq := (chainScheduleApi.call_idle_pull idle).symm.trans returned
          simp only [ok.injEq, Prod.mk.injEq] at eq
          obtain ⟨_, rfl⟩ := eq
          exact ⟨h, chain_lower_pull_none lowerLaws trivial inv idle⟩
        · simp [chainScheduleApi, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
      | failedPull tick =>
        obtain ⟨pulled, hop, lower, pull, read⟩ := admitted
        by_cases current : tick = now
        · subst tick
          obtain ⟨upper, failed, kept⟩ := chain_failed_pull lowerLaws res inv pull read
          have eq := (chainScheduleApi.call_failed_pull pull read failed).symm.trans returned
          simp only [ok.injEq, Prod.mk.injEq] at eq
          exact ⟨h, eq.2 ▸ kept⟩
        · simp [chainScheduleApi, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
      | unblock =>
        obtain ⟨h₁, h₂, loInv, upInv, frame⟩ := inv
        obtain ⟨upper, unblocked, kept⟩ := upperLaws.unblocked upInv
        have eq := (chainScheduleApi.call_unblock unblocked).symm.trans returned
        simp only [ok.injEq, Prod.mk.injEq] at eq
        exact ⟨h, eq.2 ▸ ⟨h₁, h₂, loInv, kept, frame⟩⟩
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
#print axioms chain_upper_writeback
#print axioms Reach.withScheduleCalls
#print axioms chain_schedule_reach

end Machines.Calls
