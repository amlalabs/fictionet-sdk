import StackProofs.Top.Glue.PollEntryUdpErrors
import StackProofs.Top.Glue.PollEntryRoutesSpec

/-! # Admitted-clock reachability (`ReachAt`) and closing-sweep history preservation

Provides:
1. `ReachAt`: multi-step reachability over the unmodified native machine where
   every call timestamp `now` satisfies `okT now`, with zero wrapper operations
   and zero extra model events, projecting directly to native `Reach`
   (`ReachAt.toReach`).
2. `Lawful.reachAt`, `chain_schedule_reachAt`, `chain_acquire_schedule_reachAt`,
   `chain_socket_sync_reachAt_of`, `chain_routes_reachAt_of`,
   `poll_transport_choice_reachAt_invariant`, and `chain_transport_idle_reachAt_of`:
   arbitrary-`okT` counterparts of the existing `Reach` induction theorems.
3. Instantiated `AdmittedClockJoinedBundle` transfers at `okT := fun now => now = T`
   (`T.val < U64.max`), including `outerChainInvAtIpCeiling_of_schedule_reachAt`,
   `outerChainInvAtIpCeiling_of_configured_reachAt`, unconditional upper-transport
   call preservation (`chain_upper_call_keeps_outerChainInvAtIpCeiling`), and full
   closing-sweep preservation (`finish_egress_poll_preserves_outerChainInvAtIpCeiling`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Generic `ReachAt` and arbitrary-`okT` reach combinators -/

section GenericReachAt

variable {S Bl Ab Rf Ur Rq Rd N K Q A : Type}

/-- Multi-step reachability over an unmodified native `layer.Takes` and `Api`
in which every step's native timestamp `now` satisfies `okT now`. -/
inductive ReachAt (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (api : Api S Q A)
    (backUp : Ur → Ab → Prop) (okT : U64 → Prop) (s₀ : S)
    (sized : Rq → Nat → Prop := fun _ _ => True) : S → Prop
  | start : ReachAt m api backUp okT s₀ sized s₀
  | step {s s' : S} {now : U64} {k : CallKind} :
      ReachAt m api backUp okT s₀ sized s →
      okT now →
      OneCall m api backUp sized now s s' k →
      ReachAt m api backUp okT s₀ sized s'

/-- Every single `OneCall` lifts directly to a single step of native `Reach`. -/
theorem oneCall_toReach {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
    {backUp : Ur → Ab → Prop} {sized : Rq → Nat → Prop} {s₀ s s' : S} {now : U64} {k : CallKind}
    (prev : Reach m api backUp s₀ sized s) (c : OneCall m api backUp sized now s s' k) :
    Reach m api backUp s₀ sized s' := by
  cases c with
  | arrive h neq => exact .arrive prev h neq
  | refused h bk hr => exact .refused prev h bk hr
  | release h hr => exact .release prev h hr
  | heldRefused h hh bk hr hrel => exact .heldRefused prev h hh bk hr hrel
  | call hadm hcall => exact .call prev hadm hcall
  | pull h => exact .pull prev h
  | pulledRefused h bk hr => exact .pulledRefused prev h bk hr
  | want h => exact .want prev h
  | prepare h => exact .prepare prev h
  | emit hp hl he => exact .emit prev hp hl he
  | unsent hp hu => exact .unsent prev hp hu
  | deferred hp hd => exact .deferred prev hp hd
  | wrap hh hl hsz hw => exact .wrap prev hh hl hsz hw

/-- Project `ReachAt` directly to unmodified native `Reach`. -/
theorem ReachAt.toReach {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
    {backUp : Ur → Ab → Prop} {okT : U64 → Prop} {s₀ s : S} {sized : Rq → Nat → Prop}
    (run : ReachAt m api backUp okT s₀ sized s) :
    Reach m api backUp s₀ sized s := by
  induction run with
  | start => exact .start
  | step _ _ c ih => exact oneCall_toReach ih c

/-- Append two `ReachAt` segments under the same `okT`. -/
theorem ReachAt.append {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
    {backUp : Ur → Ab → Prop} {okT : U64 → Prop} {s₀ s₁ s₂ : S} {sized : Rq → Nat → Prop}
    (r₁ : ReachAt m api backUp okT s₀ sized s₁)
    (r₂ : ReachAt m api backUp okT s₁ sized s₂) :
    ReachAt m api backUp okT s₀ sized s₂ := by
  induction r₂ with
  | start => exact r₁
  | step _ hnow c ih => exact .step ih hnow c

/-- Weaken the timestamp predicate `okT` along any implication. -/
theorem ReachAt.weaken_okT {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
    {backUp : Ur → Ab → Prop} {okT₁ okT₂ : U64 → Prop} {s₀ s : S} {sized : Rq → Nat → Prop}
    (imp : ∀ t, okT₁ t → okT₂ t) (run : ReachAt m api backUp okT₁ s₀ sized s) :
    ReachAt m api backUp okT₂ s₀ sized s := by
  induction run with
  | start => exact .start
  | step _ hnow c ih => exact .step ih (imp _ hnow) c

/-- Arbitrary-`okT` counterpart of `Lawful.reach`: any `Lawful` + `Answers`
machine at `okT` preserves its invariant across every `ReachAt ... okT` run. -/
theorem Lawful.reachAt {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
    {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {inside : S → U64 → Prop}
    (hm : Lawful m api bound back backUp Inv sized sizedDown okT inside)
    (ha : Answers m backUp Inv okT) {s₀ s : S}
    (run : ReachAt m api backUp okT s₀ sized s)
    {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (i : Inv s₀ h) :
    ∃ h', Inv s h' := by
  induction run with
  | start => exact ⟨h, i⟩
  | step _ hnow c ih =>
    obtain ⟨hmid, jmid⟩ := ih
    obtain ⟨h', _, _, j'⟩ := hm.oneCall ha hnow c jmid
    exact ⟨h', j'⟩

theorem chain_lower_pull_none_at
    {L U Bl Ab Ab' Rf Ur Ur' Rq Rq' Rd N KL KU Q A Q' A' : Type}
    {headerEvidence : Option (L → Prop)}
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api : Api L Q A} {bound : Nat} {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {inside : L → U64 → Prop} {arrivalOk : Bl → Prop}
    (lawful : Lawful lo api bound back backMid lowerInv sizedMid sizedDown okT inside arrivalOk headerEvidence)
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

theorem chain_failed_pull_at
    {L U Bl Ab Ab' Rf Ur Ur' Rq Rq' Rd N KL KU Q A Q' A' : Type}
    {headerEvidence : Option (L → Prop)}
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api : Api L Q A} {bound : Nat} {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {inside : L → U64 → Prop}
    (laws : Lawful lo api bound back backMid lowerInv sizedMid sizedDown okT inside (fun _ => True) headerEvidence)
    (res : JoinResolution lo up lowerInv upperInv okT)
    {state : layer.Chain L U Rq' Rq N} {tick : U64} {hop : U128} {middle lower : L}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv state history)
    (pull : lo.pull state.lower tick = ok (.Taken, middle))
    (read : lo.LayerInst.take_failed_v6 middle = ok (some hop, lower)) :
    ∃ upper, up.LayerInst.failed_v6 state.upper tick hop = ok upper ∧
      ChainInv lo up lowerInv upperInv { state with lower, upper } history := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨p, s, pulledEq, j₁⟩ := laws.pull tick timeOk i₁
  rw [pull] at pulledEq
  simp only [ok.injEq, Prod.mk.injEq] at pulledEq
  obtain ⟨rfl, rfl⟩ := pulledEq
  obtain ⟨notice, l, readEq, il⟩ := res.takeFailed j₁
  rw [read] at readEq
  simp only [ok.injEq, Prod.mk.injEq] at readEq
  obtain ⟨rfl, rfl⟩ := readEq
  obtain ⟨upper, report, iu⟩ := res.failed hop j₁ read timeOk i₂
  refine ⟨upper, report, _, _, il, iu,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, lk.up, lk.down, lk.failed,
    lk.waiting, eb, ev, ed, eu, ea, eh]

/-- Arbitrary-`okT` counterpart of `chain_schedule_reach`. -/
theorem chain_schedule_reachAt
    {L U Bl Ab Ab' Rf Ur Ur' Rq Rq' Rd N KL KU K Q A Q' A' : Type}
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {chain : layer.Takes (layer.Chain L U Rq' Rq N) Bl Ab' Rf Ur' Rq' Rd N K}
    {baseApi : Api (layer.Chain L U Rq' Rq N) Q' A'}
    {lowerApi : Api L Q A} {lowerBound chainBound : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedMid : Rq → Nat → Prop} {sizedUp : Rq' → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {lowerInside : L → U64 → Prop}
    {chainInside : layer.Chain L U Rq' Rq N → U64 → Prop}
    (lowerLaws : Lawful lo lowerApi lowerBound back backMid lowerInv sizedMid sizedDown okT lowerInside)
    {upperApi : Api U Q' A'} {upperBound : Nat} {upperInside : U → U64 → Prop} {upperArrival : Ab → Prop}
    (upperLaws : Lawful up upperApi upperBound backMid backUp upperInv sizedUp sizedMid okT upperInside upperArrival)
    (res : JoinResolution lo up lowerInv upperInv okT)
    (chainLaws : Lawful chain baseApi chainBound back backUp (ChainInv lo up lowerInv upperInv)
      sizedUp sizedDown okT chainInside)
    (answers : Answers chain backUp (ChainInv lo up lowerInv upperInv) okT)
    {initial final : layer.Chain L U Rq' Rq N}
    (run : ReachAt chain (chainScheduleApi lo up.LayerInst baseApi) backUp okT initial sizedUp final)
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (start : ChainInv lo up lowerInv upperInv initial history) :
    ∃ nextHistory, ChainInv lo up lowerInv upperInv final nextHistory := by
  induction run with
  | start => exact ⟨history, start⟩
  | @step before after now _ _ hnow step ih =>
    obtain ⟨h, inv⟩ := ih
    have keep {k} (ordinary : OneCall chain baseApi backUp sizedUp now before after k) :
        ∃ h', ChainInv lo up lowerInv upperInv after h' :=
      let ⟨h', _, _, kept⟩ := chainLaws.oneCall answers hnow ordinary inv
      ⟨h', kept⟩
    cases step with
    | @call _ request answer admitted returned =>
      cases request with
      | inl q =>
        change baseApi.admits before q at admitted
        change (do
          let (value, state) ← baseApi.call before now q
          ok (Sum.inl value, state)) = ok (answer, after) at returned
        obtain ⟨value, state, called, kept⟩ := chainLaws.call now hnow q admitted inv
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
            obtain ⟨h', _, kept⟩ := chain_lower_prepare_none lowerLaws hnow inv idle
            exact ⟨h', kept⟩
          · simp [chainScheduleApi, current] at returned
            obtain ⟨_, rfl⟩ := returned
            exact ⟨h, inv⟩
        | sendUpper tick room assembled =>
          obtain ⟨written, bytes, send⟩ := admitted
          by_cases current : tick = now
          · subst tick
            have eq := (chainScheduleApi.call_send_upper send).symm.trans returned
            simp only [ok.injEq, Prod.mk.injEq] at eq
            obtain ⟨_, rfl⟩ := eq
            obtain ⟨_, _, _, kept⟩ := scheduledUpperSend.keeps_history lowerLaws upperLaws hnow inv send
            exact ⟨_, kept⟩
          · simp [chainScheduleApi, current] at returned
            obtain ⟨_, rfl⟩ := returned
            exact ⟨h, inv⟩
        | reserveUpper tick =>
          obtain ⟨written, grant, reserve⟩ := admitted
          by_cases current : tick = now
          · subst tick
            have eq := (chainScheduleApi.call_reserve_upper reserve).symm.trans returned
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj eq
            obtain ⟨_, _, kept⟩ := scheduledUpperReserve.keeps_history lowerLaws upperLaws hnow inv reserve
            exact ⟨_, kept⟩
          · simp [chainScheduleApi, current] at returned
            obtain ⟨_, rfl⟩ := returned
            exact ⟨h, inv⟩
        | retryUpper tick =>
          obtain ⟨written, retry⟩ := admitted
          by_cases current : tick = now
          · subst tick
            have eq := (chainScheduleApi.call_retry_upper retry).symm.trans returned
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj eq
            exact scheduledUpperRetry.keeps_history lowerLaws upperLaws res hnow inv retry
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
            exact ⟨h, chain_lower_pull_none_at lowerLaws hnow inv idle⟩
          · simp [chainScheduleApi, current] at returned
            obtain ⟨_, rfl⟩ := returned
            exact ⟨h, inv⟩
        | failedPull tick =>
          obtain ⟨pulled, hop, lower, pull, read⟩ := admitted
          by_cases current : tick = now
          · subst tick
            obtain ⟨upper, failed, kept⟩ := chain_failed_pull_at lowerLaws res hnow inv pull read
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

/-- Helper lifting any `OneCall` across API wrappers by dispatching `.call` to
`onCall` and replaying every non-call constructor directly into `onOther`. -/
theorem dispatchOneCall {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K}
    {Q₁ A₁ Q₂ A₂ : Type} {api₁ : Api S Q₁ A₁} {api₂ : Api S Q₂ A₂}
    {backUp : Ur → Ab → Prop} {sized : Rq → Nat → Prop} {okT : U64 → Prop}
    {before after : S} {now : U64} {k : CallKind} {P : Prop}
    (hnow : okT now) (step : OneCall m api₁ backUp sized now before after k)
    (onCall : ∀ q x, api₁.admits before q → api₁.call before now q = ok (x, after) → P)
    (onOther : ReachAt m api₂ backUp okT before sized after → P) : P := by
  cases step with
  | call hadm hcall => exact onCall _ _ hadm hcall
  | arrive h neq => exact onOther (.step .start hnow (.arrive h neq))
  | refused h bk hr => exact onOther (.step .start hnow (.refused h bk hr))
  | release h hr => exact onOther (.step .start hnow (.release h hr))
  | heldRefused h hh bk hr hrel => exact onOther (.step .start hnow (.heldRefused h hh bk hr hrel))
  | pull h => exact onOther (.step .start hnow (.pull h))
  | pulledRefused h bk hr => exact onOther (.step .start hnow (.pulledRefused h bk hr))
  | want h => exact onOther (.step .start hnow (.want h))
  | prepare h => exact onOther (.step .start hnow (.prepare h))
  | emit hp hl he => exact onOther (.step .start hnow (.emit hp hl he))
  | unsent hp hu => exact onOther (.step .start hnow (.unsent hp hu))
  | deferred hp hd => exact onOther (.step .start hnow (.deferred hp hd))
  | wrap hh hl hsz hw => exact onOther (.step .start hnow (.wrap hh hl hsz hw))

/-- Arbitrary-`okT` counterpart of `chain_routes_reach_of`. -/
theorem chain_routes_reachAt_of
    {L₁ L₂ U Bl Ab Ab' Ab'' Rf Ur₁ Ur₂ Ur₃ Rq₁ Rq₂ Rq₃ Rd N K₁ K₂ KNet KTrans KChain : Type}
    {Q₁ A₁ Q₂ A₂ Q₃ A₃ QBase ABase LC IC : Type}
    {lo : layer.Takes L₁ Bl Ab Rf Ur₁ Rq₁ Rd N K₁}
    {up : layer.Takes L₂ Ab Ab' Ur₁ Ur₂ Rq₂ Rq₁ N K₂}
    {netTakes : layer.Takes (layer.Chain L₁ L₂ Rq₂ Rq₁ N) Bl Ab' Rf Ur₂ Rq₂ Rd N KNet}
    {transTakes : layer.Takes U Ab' Ab'' Ur₂ Ur₃ Rq₃ Rq₂ N KTrans}
    {chain : layer.Takes (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N)
      Bl Ab'' Rf Ur₃ Rq₃ Rd N KChain}
    {ci : Q₂ → Bool} {ai : A₂ → Bool}
    {I₁ : L₁ → List (Ev Bl Ab Rq₁ Ur₁ Rd Rf Q₁ A₁ N) → Prop}
    {I₂ : L₂ → List (Ev Ab Ab' Rq₂ Ur₂ Rq₁ Ur₁ Q₂ A₂ N) → Prop}
    {upperInv : U → List (Ev Ab' Ab'' Rq₃ Ur₃ Rq₂ Ur₂ Q₃ A₃ N) → Prop}
    {baseApi : Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N) QBase ABase}
    {backUp : Ur₃ → Ab'' → Prop} {sizedUp : Rq₃ → Nat → Prop} {okT : U64 → Prop}
    (baseStep : ∀ {before after}, ReachAt chain baseApi backUp okT before sizedUp after →
      ∀ {history}, ChainInv netTakes transTakes
        (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv before history →
      ∃ nextHistory, ChainInv netTakes transTakes
        (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv after nextHistory)
    {applyLink : L₁ → LC → Result L₁} {applyIp : L₂ → IC → Result L₂}
    {callOf : IC → Option Q₂}
    (hci : ∀ ic q, callOf ic = some q → ci q = true)
    (stepLink : ∀ link h₁ lc, I₁ link h₁ → ∃ link', applyLink link lc = ok link' ∧ I₁ link' h₁)
    (stepIp : ∀ ip h₂ ic, I₂ ip h₂ →
      ∃ ip', applyIp ip ic = ok ip' ∧ I₂ ip' (appendOptCall h₂ (callOf ic)))
    {initial final : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N}
    (run : ReachAt chain (chainRoutesApiOf applyLink applyIp baseApi) backUp okT initial sizedUp final)
    {history : List (Ev Bl Ab'' Rq₃ Ur₃ Rd Rf Q₃ A₃ N)}
    (start : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂))
      upperInv initial history) :
    ∃ nextHistory, ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂))
      upperInv final nextHistory := by
  induction run with
  | start => exact ⟨history, start⟩
  | @step before after now _ _ hnow step ih =>
    obtain ⟨h, inv⟩ := ih
    refine dispatchOneCall hnow step ?_ (fun sub => baseStep sub inv)
    intro request answer admitted returned
    cases request with
    | inl q =>
      obtain ⟨⟨value, state⟩, called, hok⟩ := Library.bind_ok_inv returned
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
      exact baseStep (.step .start hnow (.call admitted called)) inv
    | inr rcall =>
      cases rcall with
      | inl lc =>
        obtain ⟨link', hset, hok⟩ := Library.bind_ok_inv returned
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
        refine ⟨h, chain_outer_link_routes_step inv ?_⟩
        intro h₁ hi₁
        obtain ⟨link'', hset'', hi₁'⟩ := stepLink before.lower.lower h₁ lc hi₁
        cases Library.ok_inj (hset.symm.trans hset'')
        exact hi₁'
      | inr ic =>
        obtain ⟨ip', hset, hok⟩ := Library.bind_ok_inv returned
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
        refine ⟨h, chain_outer_ip_routes_step (fun q hq => hci ic q hq) inv ?_⟩
        intro h₂ hi₂
        obtain ⟨ip'', hset'', hi₂'⟩ := stepIp before.lower.upper h₂ ic hi₂
        cases Library.ok_inj (hset.symm.trans hset'')
        exact hi₂'

end GenericReachAt

#print axioms oneCall_toReach
#print axioms ReachAt.toReach
#print axioms ReachAt.append
#print axioms ReachAt.weaken_okT
#print axioms Lawful.reachAt
#print axioms chain_schedule_reachAt
#print axioms chain_routes_reachAt_of

end StackGlue.Poll
