module
public import LayerJoin.ChainScheduledSend
@[expose] public section

open Aeneas Aeneas.Std Result fictionet_core

namespace Machines.Calls

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}

/-- Prepare an upper reservation at this tick and compute its grant length.
The lower layer only resolves the selected request's header. -/
def scheduledUpperReserve
    (lower : layer.Layer L Rq Rd N) (upper : layer.Layer U Rq' Rq N)
    (s : layer.Chain L U Rq' Rq N) (tick : U64) :
    Result (Option (layer.Chain L U Rq' Rq N × Usize)) := do
  let (offer, upperPrepared) ← upper.prepare s.upper tick
  match offer with
  | none => ok none
  | some unit =>
    let (resolved, lowerPrepared) ← lower.header s.lower unit.requested
    match resolved with
    | .Now outer =>
      let total ← outer.len + unit.len
      let grant := if total < outer.least then outer.least else total
      ok (some (⟨lowerPrepared, upperPrepared, .Upper outer.len unit.requested total⟩, grant))
    | .Later => ok none
    | .Never _ => ok none

theorem scheduledUpperReserve.of_parts
    {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N}
    {s : layer.Chain L U Rq' Rq N} {tick : U64}
    {upperPrepared : U} {lowerPrepared : L} {total : Usize}
    {unit : layer.Header Rq} {outer : layer.Header Rd}
    (prepared : upper.prepare s.upper tick = ok (some unit, upperPrepared))
    (header : lower.header s.lower unit.requested = ok (.Now outer, lowerPrepared))
    (added : outer.len + unit.len = ok total) :
    scheduledUpperReserve lower upper s tick =
      ok (some (⟨lowerPrepared, upperPrepared, .Upper outer.len unit.requested total⟩,
        if total < outer.least then outer.least else total)) := by
  simp [scheduledUpperReserve, prepared, header, added]

/-- Reservation keeps the prepared component states without logging a
send. Any history growth belongs to the actual upper prepare. -/
theorem scheduledUpperReserve.keeps_history
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedUp : Rq' → Nat → Prop} {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {insideLower : L → U64 → Prop} {insideUpper : U → U64 → Prop}
    {arrivalLower : Bl → Prop} {arrivalUpper : Ab → Prop}
    {fillsLo : Option (Rq → Nat)} (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower (fills := fillsLo))
    {fillsUp : Option (Rq' → Nat)} (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper (fills := fillsUp))
    {s after : layer.Chain L U Rq' Rq N} {tick : U64} {grant : Usize}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv s history)
    (reserve : scheduledUpperReserve lo.LayerInst up.LayerInst s tick = ok (some (after, grant))) :
    ∃ nextHistory, GrownOnly (insideUpper s.upper tick) (callTime tick) history nextHistory ∧
      ChainInv lo up lowerInv upperInv after nextHistory := by
  obtain ⟨lowerHistory, upperHistory, lowerLive, upperLive, linked, below, came,
    down, out, above, lost, deferrals⟩ := inv
  obtain ⟨offer, upper, _, prepared, grewUpper, keptUpper, _⟩ :=
    upperLaws.prepare tick timeOk upperLive
  unfold scheduledUpperReserve at reserve
  rw [prepared, bind_ok, uncurry_apply_pair] at reserve
  cases offer with
  | none => cases Library.ok_inj reserve
  | some unit =>
    obtain ⟨resolved, lower, header, keptLower, _⟩ := lowerLaws.header unit.requested lowerLive
    dsimp only at reserve
    rw [header, bind_ok, uncurry_apply_pair] at reserve
    cases resolved with
    | Later | Never _ => cases Library.ok_inj reserve
    | Now _ =>
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (Library.ok_inj reserve))
      obtain ⟨next, grew, linked, below, came, down, out, above, lost, deferrals⟩ :=
        chain_grown (GrownOnly.refl (P := False) (now := callTime tick) lowerHistory) grewUpper
          linked below came down out above lost deferrals
      exact ⟨next, grew.mono (fun why => why.resolve_left id),
        _, _, keptLower, keptUpper, linked, below, came, down, out, above, lost, deferrals⟩

/-- Settle a refused or deferred upper offer before the next lower call. -/
def scheduledUpperRetry
    (lower : layer.Layer L Rq Rd N) (upper : layer.Layer U Rq' Rq N)
    (s : layer.Chain L U Rq' Rq N) (tick : U64) :
    Result (Option (layer.Chain L U Rq' Rq N)) := do
  let (offer, upperPrepared) ← upper.prepare s.upper tick
  match offer with
  | none => ok none
  | some unit =>
    let (resolved, lowerPrepared) ← lower.header s.lower unit.requested
    match resolved with
    | .Now _ => ok none
    | .Never why =>
      let written ← upper.unsent upperPrepared tick why
      ok (some ⟨lowerPrepared, written, .Nothing⟩)
    | .Later =>
      let wanted ← lower.want lowerPrepared tick unit.requested
      let (token, lowerWritten) ← lower.resolving_v6 wanted unit.requested
      let waiting ← match token with
        | none => ok upperPrepared
        | some t => upper.waiting_for_v6 upperPrepared t
      let written ← upper.deferred waiting tick
      ok (some ⟨lowerWritten, written, .Nothing⟩)

theorem scheduledUpperRetry.of_refusal
    {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N}
    {s : layer.Chain L U Rq' Rq N} {tick : U64}
    {upperPrepared upperWritten : U} {lowerPrepared : L}
    {unit : layer.Header Rq} {why : N}
    (prepared : upper.prepare s.upper tick = ok (some unit, upperPrepared))
    (header : lower.header s.lower unit.requested = ok (.Never why, lowerPrepared))
    (unsent : upper.unsent upperPrepared tick why = ok upperWritten) :
    scheduledUpperRetry lower upper s tick = ok (some ⟨lowerPrepared, upperWritten, .Nothing⟩) := by
  simp [scheduledUpperRetry, prepared, header, unsent]

theorem scheduledUpperRetry.of_deferral
    {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N}
    {s : layer.Chain L U Rq' Rq N} {tick : U64}
    {upperPrepared waiting upperWritten : U} {lowerPrepared wanted lowerWritten : L}
    {unit : layer.Header Rq} {token : Option U128}
    (prepared : upper.prepare s.upper tick = ok (some unit, upperPrepared))
    (header : lower.header s.lower unit.requested = ok (.Later, lowerPrepared))
    (want : lower.want lowerPrepared tick unit.requested = ok wanted)
    (resolving : lower.resolving_v6 wanted unit.requested = ok (token, lowerWritten))
    (wait : (match (generalizing := false) token with
      | none => ok upperPrepared
      | some t => upper.waiting_for_v6 upperPrepared t) = ok waiting)
    (deferred : upper.deferred waiting tick = ok upperWritten) :
    scheduledUpperRetry lower upper s tick = ok (some ⟨lowerWritten, upperWritten, .Nothing⟩) := by
  simp [scheduledUpperRetry, prepared, header, want, resolving, wait, deferred]

theorem scheduledUpperRetry.keeps_history
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedUp : Rq' → Nat → Prop} {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {insideLower : L → U64 → Prop} {insideUpper : U → U64 → Prop}
    {arrivalLower : Bl → Prop} {arrivalUpper : Ab → Prop}
    {fillsLo : Option (Rq → Nat)} (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower (fills := fillsLo))
    {fillsUp : Option (Rq' → Nat)} (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper (fills := fillsUp))
    (res : JoinResolution lo up lowerInv upperInv okT)
    {s after : layer.Chain L U Rq' Rq N} {tick : U64}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv s history)
    (retry : scheduledUpperRetry lo.LayerInst up.LayerInst s tick = ok (some after)) :
    ∃ nextHistory, ChainInv lo up lowerInv upperInv after nextHistory := by
  obtain ⟨lowerHistory, upperHistory, lowerLive, upperLive, linked, below, came,
    down, out, above, lost, deferrals⟩ := inv
  obtain ⟨offer, upper, preparedHistory, prepared, grewUpper, keptUpper, outputs⟩ :=
    upperLaws.prepare tick timeOk upperLive
  cases offer with
  | none => simp [scheduledUpperRetry, prepared] at retry
  | some unit =>
    obtain ⟨_, _, _, refuseUpper, deferUpper⟩ := outputs unit rfl
    obtain ⟨resolved, lower, header, keptLower, _, _, refuseLower⟩ :=
      lowerLaws.header unit.requested lowerLive
    obtain ⟨next, _, linked, below, came, down, out, above, lost, deferrals⟩ :=
      chain_grown (GrownOnly.refl (P := False) (now := callTime tick) lowerHistory) grewUpper
        linked below came down out above lost deferrals
    cases resolved with
    | Now _ => simp [scheduledUpperRetry, prepared, header] at retry
    | Never why =>
      obtain ⟨written, unsent, keptUpper⟩ := refuseUpper why
      have eq := Option.some.inj (Library.ok_inj
        ((of_refusal prepared header unsent).symm.trans retry))
      subst after
      exact ⟨next, _, _, refuseLower why rfl tick timeOk, keptUpper,
        ⟨by simp [linked.up], by simp [Item.asked, linked.down], by simp [linked.failed],
          by simp [linked.waiting]⟩, by simp [below], by simp [came], by simp [down],
        by simp [out], by simp [above], lost, by simp [deferrals.lower], by simp [deferrals.upper],
        by simp [deferrals.resolving], by simp [deferrals.failed]⟩
    | Later =>
      obtain ⟨wanted, want, keptWanted⟩ := lowerLaws.want tick timeOk unit.requested keptLower
      obtain ⟨token, lowerWritten, resolving, keptResolved⟩ := res.resolving unit.requested keptWanted
      obtain ⟨defaultWritten, defaultDeferred, defaultKept⟩ := deferUpper
      obtain ⟨waiting, written, wait, deferred, keptDeferred⟩ : ∃ waiting written,
          (match token with
            | none => ok upper
            | some t => up.LayerInst.waiting_for_v6 upper t) = ok waiting ∧
          up.LayerInst.deferred waiting tick = ok written ∧
          upperInv written ((preparedHistory ++ token.toList.map fun t => Ev.waiting t.val) ++
            [Ev.deferred (callTime tick)]) := by
        cases token with
        | none => exact ⟨upper, defaultWritten, rfl, defaultDeferred, by simpa using defaultKept⟩
        | some t =>
          obtain ⟨waiting, written, wait, deferred, kept⟩ :=
            res.waiting t keptWanted resolving timeOk defaultDeferred defaultKept upperLive prepared keptUpper
          exact ⟨waiting, written, wait, deferred, by simpa using kept⟩
      have eq := Option.some.inj (Library.ok_inj
        ((of_deferral prepared header want resolving wait deferred).symm.trans retry))
      subst after
      obtain ⟨linked, below, came, down, out, above, lost, deferrals⟩ :=
        chain_resolution_step token linked below came down out above lost deferrals
      obtain ⟨next, _, linked, below, came, down, out, above, lost, deferrals⟩ :=
        chain_grown (GrownOnly.refl (P := False) (now := callTime tick) _)
          (GrownOnly.one (P := True) trivial _) linked below came down out above lost deferrals
      exact ⟨next, _, _, keptResolved, keptDeferred, linked, below, came, down, out, above, lost, deferrals⟩

/-- Scheduler operations performed separately from the ordinary chain calls. -/
inductive ChainScheduleCall where
  | prepare (tick : U64)
  | sendUpper (tick : U64) (room assembled : Slice U8)
  | reserveUpper (tick : U64)
  | retryUpper (tick : U64)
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
    | .inr (.sendUpper tick room assembled) => ∃ after bytes,
      scheduledUpperSend lower.LayerInst upper state tick room assembled = ok (some (after, bytes))
    | .inr (.reserveUpper tick) => ∃ after grant,
      scheduledUpperReserve lower.LayerInst upper state tick = ok (some (after, grant))
    | .inr (.retryUpper tick) => ∃ after,
      scheduledUpperRetry lower.LayerInst upper state tick = ok (some after)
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
    | .inr (.sendUpper tick room assembled) =>
      if tick = now then do
        let sent ← scheduledUpperSend lower.LayerInst upper state tick room assembled
        match sent with
        | some (after, _) => ok (.inr true, after)
        | none => ok (.inr false, state)
      else ok (.inr false, state)
    | .inr (.reserveUpper tick) =>
      if tick = now then do
        let reservation ← scheduledUpperReserve lower.LayerInst upper state tick
        match reservation with
        | some (after, _) => ok (.inr true, after)
        | none => ok (.inr false, state)
      else ok (.inr false, state)
    | .inr (.retryUpper tick) =>
      if tick = now then do
        let retry ← scheduledUpperRetry lower.LayerInst upper state tick
        match retry with
        | some after => ok (.inr true, after)
        | none => ok (.inr false, state)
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

theorem chainScheduleApi.call_send_upper
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state after : layer.Chain L U Rq' Rq N} {tick : U64}
    {room assembled : Slice U8} {bytes : List U8}
    (send : scheduledUpperSend lo.LayerInst up state tick room assembled = ok (some (after, bytes))) :
    (chainScheduleApi lo up api).call state tick (.inr (.sendUpper tick room assembled)) =
      ok (.inr true, after) := by
  simp [chainScheduleApi, send]

theorem chainScheduleApi.call_reserve_upper
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state after : layer.Chain L U Rq' Rq N} {tick : U64} {grant : Usize}
    (reserve : scheduledUpperReserve lo.LayerInst up state tick = ok (some (after, grant))) :
    (chainScheduleApi lo up api).call state tick (.inr (.reserveUpper tick)) =
      ok (.inr true, after) := by
  simp [chainScheduleApi, reserve]

theorem chainScheduleApi.call_retry_upper
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state after : layer.Chain L U Rq' Rq N} {tick : U64}
    (retry : scheduledUpperRetry lo.LayerInst up state tick = ok (some after)) :
    (chainScheduleApi lo up api).call state tick (.inr (.retryUpper tick)) =
      ok (.inr true, after) := by
  simp [chainScheduleApi, retry]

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
    {middle lower : L} {upper : U} {tick : U64} {hop : U128}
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
    {fillsLo : Option (Rq → Nat)} (lawful : Lawful lo api bound back backMid lowerInv sizedMid sizedDown okT inside arrivalOk (fills := fillsLo))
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
    {fillsLo : Option (Rq → Nat)} (laws : Lawful lo api bound back backMid lowerInv sizedMid sizedDown (fun _ => True) inside (fills := fillsLo))
    (res : JoinResolution lo up lowerInv upperInv (fun _ => True))
    {state : layer.Chain L U Rq' Rq N} {tick : U64} {hop : U128} {middle lower : L}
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
    {fillsLo : Option (Rq → Nat)} (lowerLaws : Lawful lo lowerApi lowerBound back backMid lowerInv sizedMid sizedDown
      (fun _ => True) lowerInside (fills := fillsLo))
    {upperApi : Api U Q' A'} {upperBound : Nat} {upperInside : U → U64 → Prop} {upperArrival : Ab → Prop}
    (upperLaws : Lawful up
      upperApi upperBound backMid backUp upperInv sizedUp sizedMid
      (fun _ => True) upperInside upperArrival)
    (res : JoinResolution lo up lowerInv upperInv (fun _ => True))
    {fills : Option (Rq' → Nat)} (chainLaws : Lawful chain baseApi chainBound back backUp (ChainInv lo up lowerInv upperInv)
      sizedUp sizedDown (fun _ => True) chainInside (fills := fills))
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
      | sendUpper tick room assembled =>
        obtain ⟨written, bytes, send⟩ := admitted
        by_cases current : tick = now
        · subst tick
          have eq := (chainScheduleApi.call_send_upper send).symm.trans returned
          simp only [ok.injEq, Prod.mk.injEq] at eq
          obtain ⟨_, rfl⟩ := eq
          obtain ⟨_, _, _, kept⟩ := scheduledUpperSend.keeps_history lowerLaws upperLaws trivial inv send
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
          obtain ⟨_, _, kept⟩ := scheduledUpperReserve.keeps_history lowerLaws upperLaws trivial inv reserve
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
          exact scheduledUpperRetry.keeps_history lowerLaws upperLaws res trivial inv retry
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
#print axioms chain_scheduled_upper_emit
#print axioms scheduledUpperSend.of_parts
#print axioms scheduledUpperSend.of_emit_through
#print axioms scheduledUpperSend.write_lengths
#print axioms scheduledUpperSend.keeps_history
#print axioms scheduledUpperReserve.of_parts
#print axioms scheduledUpperReserve.keeps_history
#print axioms scheduledUpperRetry.keeps_history
#print axioms chainScheduleApi.call_reserve_upper
#print axioms chainScheduleApi.call_send_upper
#print axioms Reach.withScheduleCalls
#print axioms chain_schedule_reach

end Machines.Calls
