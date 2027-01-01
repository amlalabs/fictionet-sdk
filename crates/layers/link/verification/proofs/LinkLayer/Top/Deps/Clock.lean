import RfcFormLinkCalls.Routers
import LinkLayer.Effect.New
import LinkLayer.Lemmas.Nd.NowRs
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.CleanAt
import LinkLayer.Inv.State.Quiet
import LinkLayer.Inv.State.NsLate
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Record.Clause.Station
import LinkLayer.Effect.Constants
import LinkLayer.Top.Deps.Crossed

/-! # The clock of a link and of its log

The facts every call of the top proof uses: what one step of the rules does to the clock, and that a log's latest time is
the clock of the state it leads to. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open LinkLayerForm (LinkCrossed)
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ## Section 2: Core `Runs`, `Kept`, `Clock`, `CleanAt`, `TopExtra`, and `TopRel` lemmas -/

/-- Exact clock tracking for `Station.Step`. -/
theorem station_step_clock {sc : _root_.Link.Station.Config}
    {arp arp' : _root_.Link.Station.State} {se : _root_.Link.Station.Ev}
    (hs : _root_.Link.Station.Step sc arp se arp') :
    match (_root_.Link.Station.rfc sc).time se with
    | none => arp'.clock = arp.clock
    | some t => arp.clock ≤ t ∧ arp'.clock = t := by
  cases se with
  | bad _ _ => obtain ⟨-, rfl⟩ := hs; rfl
  | ip _ _ _ => obtain ⟨-, -, -, rfl⟩ := hs; rfl
  | arpBad _ _ _ => obtain ⟨-, -, -, rfl⟩ := hs; rfl
  | arpIgnored _ _ => obtain ⟨-, -, -, rfl⟩ := hs; rfl
  | arp _ _ t _ _ =>
    replace hs := LinkStationStep.arp_iff.mp hs
    have hle := hs.clock_le
    obtain rfl := hs.next
    exact ⟨hle, rfl⟩
  | reply _ _ => replace hs := LinkStationStep.reply_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; obtain rfl := hs.next; rfl
  | send _ _ => obtain ⟨-, rfl⟩ := hs; rfl
  | request t _ _ _ _ =>
    replace hs := LinkStationStep.request_iff.mp hs
    have hle := hs.clock_le
    obtain rfl := hs.next
    exact ⟨hle, rfl⟩
  | flush t _ _ =>
    obtain ⟨hle, -, -, rfl⟩ := hs
    exact ⟨hle, rfl⟩
  | taken => subst hs; rfl
  | forget _ _ => obtain ⟨-, -, rfl⟩ := hs; rfl

/-- Exact clock tracking for one `Link.Calls.Step`. -/
theorem step_clock {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hs : _root_.Link.Calls.Step c q e q') :
    match (_root_.Link.Calls.rfc c).time e with
    | none => q'.arp.clock = q.arp.clock
    | some t => q.arp.clock ≤ t ∧ q'.arp.clock = t := by
  cases e with
  | deferred t => obtain ⟨hle, _, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | station se =>
    replace hs := LinkStep.station_iff.mp hs
    obtain ⟨arp', m, hs⟩ := hs
    have hst := hs.station
    obtain rfl := hs.next
    have hc := station_step_clock hst
    cases se <;> exact hc
  | ipv6DisabledDrop _ _ => replace hs := LinkStep.ipv6DisabledDrop_iff.mp hs; obtain rfl := hs.next; rfl
  | tick t => obtain ⟨hle, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | arpResolutionFailed _ => replace hs := LinkStep.arpResolutionFailed_iff.mp hs; obtain rfl := hs.next; rfl
  | nd _ _ t _ _ out _ _ =>
    replace hs := LinkStep.nd_iff.mp hs
    obtain ⟨_, hs⟩ := hs
    have hle := hs.clock_le
    have hrest := hs.outcome
    cases out with
    | discard => obtain rfl := hs.discard_next; exact ⟨hle, rfl⟩
    | accept _ _ => obtain ⟨_, -, -, rfl⟩ := hrest; exact ⟨hle, rfl⟩
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    replace hs := LinkStep.na_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | dropUnresolvedNa t _ =>
    replace hs := LinkStep.dropUnresolvedNa_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | expireUnresolvedAnycastNa t _ =>
    replace hs := LinkStep.expireUnresolvedAnycastNa_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | ns t _ _ _ _ _ _ _ =>
    replace hs := LinkStep.ns_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | nsUnsendable t _ _ =>
    replace hs := LinkStep.nsUnsendable_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | nsEnds t _ =>
    replace hs := LinkStep.nsEnds_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | dadNs t _ _ _ _ _ _ =>
    replace hs := LinkStep.dadNs_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | dadEnd t _ =>
    replace hs := LinkStep.dadEnd_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | rs t _ _ _ _ _ =>
    replace hs := LinkStep.rs_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | nud t _ _ _ =>
    replace hs := LinkStep.nud_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain ⟨_, _, _, rfl⟩ := hs.next_applyNud; exact ⟨hle, rfl⟩
  | resolve t _ =>
    replace hs := LinkStep.resolve_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | send6 t f hop _ _ =>
    replace hs := LinkStep.send6_iff.mp hs
    obtain ⟨_, hs⟩ := hs
    have hle := hs.clock_le
    have hrest := hs.next
    change q.arp.clock ≤ t ∧ q'.arp.clock = t
    by_cases hmc : _root_.Link.Nd.isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest
      subst hrest
      refine ⟨hle, ?_⟩
      dsimp only [_root_.Link.Calls.State.at]
      split <;> rfl
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨_, _, -, -, -, -, rfl⟩ := hrest
      refine ⟨hle, ?_⟩
      dsimp only [_root_.Link.Calls.State.at]
      split <;> rfl
  | retargetNa _ _ =>
    replace hs := LinkStep.retargetNa_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; obtain rfl := hs.next; rfl
  | evict t claim _ =>
    replace hs := LinkStep.evict_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; have hb := hs.body
    cases claim with
    | peer | send => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨hle, rfl⟩
    | router =>
      rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨hle, rfl⟩
  | collect t _ =>
    replace hs := LinkStep.collect_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | collectDest _ => subst hs; rfl
  | collectRouter t _ =>
    replace hs := LinkStep.collectRouter_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain ⟨_, _, rfl⟩ := hs.next_eq; exact ⟨hle, rfl⟩
  | routerExpires t _ =>
    replace hs := LinkStep.routerExpires_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hle := hs.clock_le; obtain ⟨_, _, rfl⟩ := hs.next_eq; exact ⟨hle, rfl⟩
  | age t _ _ =>
    replace hs := LinkStep.age_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | address4 rq =>
    cases rq with
    | install a =>
      subst hs; change (if _ then _ else _ : _root_.Link.Calls.State).arp.clock = q.arp.clock
      split <;> rfl
    | withdraw _ => subst hs; rfl
  | request t _ _ _ =>
    obtain ⟨hle, _, -, hrest⟩ := hs
    rcases hrest with ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ <;> exact ⟨hle, rfl⟩
  | confirm t _ =>
    obtain ⟨hle, _, -, hrest⟩ := hs
    rcases hrest with ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨hle, rfl⟩
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := hs; rfl
  | deviceRefusedSend _ _ _ => subst hs; rfl
  | deviceRefusedOwn _ dropped =>
    cases dropped with
    | keep => subst hs; rfl
    | reply _ _ => replace hs := LinkStepOwn.reply_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hst := hs.station; obtain rfl := hs.next; exact station_step_clock hst
    | request _ _ _ _ _ => replace hs := LinkStepOwn.request_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hst := hs.station; obtain rfl := hs.next; exact station_step_clock hst
    | na _ _ _ _ _ _ _ _ => replace hs := LinkStepOwn.na_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
    | ns _ _ _ _ _ _ _ _ => replace hs := LinkStepOwn.ns_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
    | dadNs _ _ => replace hs := LinkStepOwn.dadNs_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
    | rs _ _ _ _ _ _ => replace hs := LinkStepOwn.rs_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | up _ _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hs; rfl
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := hs; rfl

/-- Along any run from `State.initial c`, `q.arp.clock` equals `(rfc c).latest l`. -/
theorem runs_clock_eq_latest {c : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q) :
    q.arp.clock = (_root_.Link.Calls.rfc c).latest l := by
  induction hrun with
  | nil h => subst h; rfl
  | snoc _ hstep ih =>
    rw [Machines.Calls.latest_append]
    have hc := step_clock hstep
    cases ht : (_root_.Link.Calls.rfc c).time _ with
    | none =>
      rw [ht] at hc
      simp only [Machines.Rfc.latest, ht, Option.getD_none, Nat.max_zero]
      omega
    | some t =>
      rw [ht] at hc
      simp only [Machines.Rfc.latest, ht, Option.getD_some, Nat.max_zero]
      omega

/-- Under `Runs` and `StateInv`, `(rfc c).clock l now = max s.now.val (min now.val (U64.max - 1))`. -/
theorem clock_eq_max {c : _root_.Link.Calls.Config} {s : lm.State}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (inv : StateInv c s q) (now : U64) :
    (_root_.Link.Calls.rfc c).clock l now = max s.now.val (min now.val (U64.max - 1)) := by
  simp only [Machines.Rfc.clock, Machines.callTime, ← runs_clock_eq_latest hrun, inv.clock_eq]
  omega

/-- Single-step `At` from a per-event time predicate. -/
theorem at_of_time_eq {c : _root_.Link.Calls.Config} {t : Nat}
    {es : List _root_.Link.Calls.Ev}
    (ht : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some t) :
    (_root_.Link.Calls.rfc c).At t es := by
  intro e he t' ht'
  rcases ht e he with h | h
  · rw [h] at ht'; cases ht'
  · rw [h] at ht'; exact Option.some.inj ht'.symm

theorem forall₂_append {α β : Type} {R : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hab _ ih => exact .cons hab ih

/-- `Kept` preservation across appending events `es` and crossed items `xs`. -/
theorem kept_extend {c : _root_.Link.Calls.Config}
    {l es : List _root_.Link.Calls.Ev} {q q' : _root_.Link.Calls.State}
    {h xs : LinkCrossed}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading l h)
    (hb : es.flatMap (_root_.Link.Calls.rfc c).below = Machines.Calls.tookBelow linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc c).above = Machines.Calls.tookAbove linkReading h xs)
    (hu : List.Forall₂ linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc c).up))
    (hd : List.Forall₂ linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc c).down)) :
    Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading (l ++ es) (h ++ xs) := by
  refine
    { allowed := ⟨q', runs_append hrun hrun_es⟩
      below := by
        rw [List.flatMap_append, Machines.Calls.tookBelow_append, List.nil_append, hkept.below, hb]
      above := by
        rw [List.flatMap_append, Machines.Calls.tookAbove_append, List.nil_append, hkept.above, ha]
      up := by
        simp only [Machines.Calls.ups, Machines.Rfc.madeUp, List.filterMap_append, List.flatMap_append]
        exact forall₂_append hkept.up hu
      down := by
        simp only [Machines.Calls.downs, Machines.Rfc.madeDown, List.filterMap_append, List.flatMap_append]
        exact forall₂_append hkept.down hd }

/-- Body of `TopRel` for a concrete model state `q`. -/
structure TopRelBody (c : _root_.Link.Calls.Config) (s : lm.State) (l : List _root_.Link.Calls.Ev)
    (h : LinkCrossed)
    (q : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
    (_root_.Link.Calls.Step c) l q
  kept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading l h
  inv : StateInv c s q
  solicit_at : SolicitAtInv s
  cap_fresh : ResolutionCapacity s ∧ ∀ ea ∈ q.arp.table, q.arp.clock < ea.2.merged + c.station.timeout
  /-- With a "later" at the link's time and no deadline missed, nothing is
  overdue then (`Quiet`). -/
  quiet : Quiet c s q
  /-- With a "later" recorded at the link's time while no address was
  assigned, no owed solicitation was due before then (`NsLate`). -/
  ns_late : NsLate s q
  /-- With a "later" recorded at the link's time, nothing is overdue the time
  after (`QuietNext`). -/
  quiet_next : QuietNext c s q

/-- The concrete `Rel` predicate used to prove `MeetsRfc` for `lm.State`.
Includes `SolicitAtInv s` and `∀ ea ∈ q.arp.table, q.arp.clock < ea.2.merged + c.station.timeout`
so that untimed `header` `.Never .LocalNetwork` holds at every `now : U64` without emitting
timed flushes. -/
def TopRel (c : _root_.Link.Calls.Config) (s : lm.State) (l : List _root_.Link.Calls.Ev)
    (h : LinkCrossed) : Prop :=
  ∃ q : _root_.Link.Calls.State, TopRelBody c s l h q

/-- Lateness is invariant when `missedDeadline` changes. -/
theorem overdue_with_missedDeadline (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (m : Bool) (t : Nat) :
    Late c ({ n with missedDeadline := m } : _root_.Link.Calls.NdState) t ↔ Late c n t :=
  Iff.rfl

/-- For recoverability, a solicitation waiting for an address test is not
overdue. A call may separately use `CleanAt` after refreshing those timers. -/
theorem onTime_of_cleanAt {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {l es : List _root_.Link.Calls.Ev} {q q' : _root_.Link.Calls.State} {t t' : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (inv : StateInv c s q) (inv' : StateInv c s' q') (quiet : Quiet c s q)
    (hclk_pre : s.now.val ≤ t') (hclk_post : q'.arp.clock ≤ t)
    (hclean : SettledAt c s q t' → SettledAt c s' q' t) :
    Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es t t' :=
  LinkLayerProgress.onTime_of_stateInv hrun hrun_es inv inv' quiet hclk_pre hclk_post
    (fun missed settled live perm related => hclean ⟨missed, settled, live, perm, related⟩)

/-- Any `StateInv` state at `s'.now ≤ t` with `missedDeadline = false` and `¬ Overdue c t`
automatically has `dropped = []`, hence satisfies `SettledAt c s' q' t`. -/
theorem settledAt_of_not_overdue {c : _root_.Link.Calls.Config} {s' : lm.State}
    {q' : _root_.Link.Calls.State} {t : Nat}
    (inv' : StateInv c s' q') (hle : s'.now.val ≤ t)
    (hnm' : q'.nd.missedDeadline = false) (hnod' : ¬ q'.nd.Overdue c t) :
    SettledAt c s' q' t := by
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv'.owed_nd_rel
  have hdnil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      have hx : x ∈ dropped := by rw [hd]; exact List.mem_cons_self
      rcases hdrop x hx with ⟨⟨-, hany⟩, hmd | ⟨hready, hlt, hnd⟩⟩
      · rw [hnm'] at hmd; cases hmd
      · apply hnod'
        refine ⟨inv'.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, hany, hready, ?_, ?_⟩)))⟩
        · exact hperm.mem_iff.mpr (List.mem_append_left _ hx)
        · have h1000 : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
          rw [h1000]; omega
        · rintro ⟨b, hb, -⟩
          rw [hnd _ (by omega)] at hb
          cases hb
  rw [hdnil, List.nil_append] at hperm
  exact ⟨hnm', hnod', live, hperm, hlive⟩

/-- The same inside a call, where nothing is late. -/
theorem cleanAt_of_not_overdue {c : _root_.Link.Calls.Config} {s' : lm.State}
    {q' : _root_.Link.Calls.State} {t : Nat}
    (inv' : StateInv c s' q') (hle : s'.now.val ≤ t)
    (hnm' : q'.nd.missedDeadline = false) (hnod' : ¬ Late c q'.nd t) :
    CleanAt c s' q' t :=
  ⟨hnm', hnod', (settledAt_of_not_overdue inv' hle hnm' fun over => hnod' (.of_overdue over)).2.2⟩

/-- `CleanAt` is preserved by advancing the clock from `s.now` to `now'` when `t = now'.val`. -/
theorem cleanAt_tick {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} {now' : U64}
    (inv : StateInv c s q) (hle : s.now.val ≤ now'.val)
    (hclean : CleanAt c s q now'.val) :
    CleanAt c { s with now := now' } (q.at now'.val) now'.val := by
  obtain ⟨hnm, hnod, live, hperm, hlive⟩ := hclean
  refine ⟨hnm, hnod, live, hperm, hlive.imp fun {out sol} h => ?_⟩
  refine { h with received_le := Nat.le_trans h.received_le ?_ }
  change q.arp.clock ≤ now'.val
  rw [inv.clock_eq]; exact hle

/-- `CleanAt` is preserved by any state update that leaves `q.nd` (except `missedDeadline`),
`s.owed`, `s.owed_start`, `s.owed_len`, `s.address` unchanged and sets `q'.arp.clock ≥ q.arp.clock`. -/
theorem cleanAt_of_nd_eq {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q q' : _root_.Link.Calls.State} {t : Nat}
    (hclean : CleanAt c s q t)
    (hclk : q.arp.clock ≤ q'.arp.clock)
    (hnd : { q'.nd with missedDeadline := false } = q.nd)
    (hnm' : q'.nd.missedDeadline = false)
    (haddr : s'.address = s.address)
    (howed : owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) :
    CleanAt c s' q' t := by
  have hnd_eq : q'.nd = q.nd := by
    cases hq : q'.nd
    rw [hq] at hnm' hnd
    simp only at hnm'
    subst hnm'
    exact hnd
  obtain ⟨hnm, hnod, live, hperm, hlive⟩ := hclean
  refine ⟨hnm', by rwa [hnd_eq], live, by rwa [hnd_eq], ?_⟩
  rw [howed, haddr]
  refine hlive.imp fun {out sol} h => ?_
  have frame := h.with_frame rfl (congrArg _root_.Link.Calls.NdState.own hnd_eq)
    (congrArg _root_.Link.Calls.NdState.cache hnd_eq)
  exact { frame with received_le := Nat.le_trans h.received_le hclk }

theorem runs_single {S E : Type} {step : S → E → S → Prop} {q q' : S} {e : E}
    (h : step q e q') : Machines.Rfc.Runs (fun x => x = q) step [e] q' :=
  .snoc (init := fun x => x = q) (.nil rfl) h

/-- The frame-producing events of a run are not Duplicate Address Detection
solicitations: a refused one of those changes nothing but its refusal time (it
is not counted, `StepOwn`), so it is not the refusal of an `emit`. -/
def FramesNotDad (c : _root_.Link.Calls.Config) (es : List _root_.Link.Calls.Ev) : Prop :=
  ∀ e ∈ es, (_root_.Link.Calls.rfc c).down e ≠ [] →
    ∀ t a opts ip icmp r w, e ≠ .dadNs t a opts ip icmp r w

theorem max3_add_lt {a b c d t : Nat} (h : max (max a b) c + d < t) : a + d < t ∧ c + d < t := by
  omega

theorem max_add_lt_left {a c d t : Nat} (h : max a c + d < t) : a + d < t := by
  omega

theorem max3_mid_add_lt {a b c d t : Nat} (h : max (max a b) c + d < t) : b + d < t := by
  omega

theorem nd_with_missed_false {n : _root_.Link.Calls.NdState} (h : n.missedDeadline = false) :
    { n with missedDeadline := false } = n := by
  cases n; simp only at h; subst h; rfl

/-- Any single frame-emission step (`below = []`, `above = []`, `up = []`, `down = [.frame w]`,
`time = some t`) preserves `CleanAt` at `t` when `StateInv c s' q'` holds. -/
theorem emit_frame_step_preserves_cleanAt {c : _root_.Link.Calls.Config}
    {s s' : lm.State} {q q' : _root_.Link.Calls.State} {ev : _root_.Link.Calls.Ev}
    {w : _root_.Link.Bytes} {t : Nat}
    (hstep : _root_.Link.Calls.Step c q ev q')
    (hb : (_root_.Link.Calls.rfc c).below ev = [])
    (ha : (_root_.Link.Calls.rfc c).above ev = [])
    (hu : (_root_.Link.Calls.rfc c).up ev = [])
    (hd : (_root_.Link.Calls.rfc c).down ev = [.frame w])
    (ht : (_root_.Link.Calls.rfc c).time ev = some t)
    (inv' : StateInv c s' q')
    (hcl : CleanAt c s q t) :
    CleanAt c s' q' t := by
  have hs'_now : s'.now.val = t := by
    have hclk := step_clock hstep
    rw [ht] at hclk
    rw [← inv'.clock_eq, hclk.2]
  have hm_false : ∀ m, _root_.Link.Calls.missedAt c q.nd t m → m = false := by
    intro m hm
    cases hm_v : m with
    | false => rfl
    | true =>
      exfalso; rcases hm.mp hm_v with h1 | h2
      · rw [hcl.1] at h1; cases h1
      · exact hcl.2.1 (.of_overdue h2)
  have hclean_nd : q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd t := by
    cases ev with
    | deferred _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hb
    | station se =>
      cases se with
      | request t0 _ _ _ _ =>
        simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht
        subst ht
        replace hstep := LinkStep.station_iff.mp hstep
        obtain ⟨_, m, hstep⟩ := hstep
        have hm := hstep.missed
        obtain rfl := hstep.next
        exact ⟨hm_false m hm, hcl.2.1⟩
      | reply _ _ =>
        simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht
      | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | arp _ _ _ _ _
      | send _ _ | flush _ _ _ | taken | forget _ _ =>
        simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hb ha hu hd
    | na t0 sol reply opts ip icmp r w0 =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; subst ht
      replace hstep := LinkStep.na_iff.mp hstep
      obtain ⟨pre, post, m, hstep⟩ := hstep
      have hona := hstep.owed_split
      have hm := hstep.missed
      obtain rfl := hstep.next
      refine ⟨hm_false m hm, ?_⟩
      intro hod; apply hcl.2.1; refine ⟨hod.1, ?_⟩
      rcases hod.2 with h1 | h2 | h3 | ⟨x, hx, hrest⟩ | h5
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · right; right; right; left; refine ⟨x, ?_, hrest⟩
        rw [hona]; simp only [List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    | ns t0 target act opts ip icmp r w0 =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; subst ht
      replace hstep := LinkStep.ns_iff.mp hstep
      obtain ⟨m, hstep⟩ := hstep
      have hm := hstep.missed
      obtain rfl := hstep.next
      refine ⟨hm_false m hm, ?_⟩
      intro hod; apply hcl.2.1; refine ⟨hod.1, ?_⟩
      rcases hod.2 with h1 | ⟨a, en, hc, hcas⟩ | ⟨a, act', hmem, hlt⟩ | h4 | h5
      · exact Or.inl h1
      · right; left; refine ⟨a, en, hc, ?_⟩
        by_cases hat : a = target
        · subst hat
          rcases hcas with ⟨_, hlt⟩ | ⟨_, _, _, hlt⟩ <;> (simp only [↓reduceIte] at hlt; omega)
        · rcases hcas with ⟨hr, hlt⟩ | ⟨hr, hnm, hnu, hlt⟩
          · simp only [hat, ↓reduceIte] at hlt; exact Or.inl ⟨hr, hlt⟩
          · simp only [hat, ↓reduceIte] at hlt
            refine Or.inr ⟨hr, fun h => hnm ?_, fun h => hnu ?_, hlt⟩
            · have hne : (a, _root_.Link.Nd.Host.Action.multicastNs) ≠ (target, act) := fun e => hat (congrArg Prod.fst e)
              exact (List.mem_erase_of_ne hne).mpr h
            · have hne : (a, _root_.Link.Nd.Host.Action.unicastNs) ≠ (target, act) := fun e => hat (congrArg Prod.fst e)
              exact (List.mem_erase_of_ne hne).mpr h
      · right; right; left
        by_cases hat : a = target
        · subst hat; exfalso
          simp only [↓reduceIte,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.getD_some] at hlt
          rcases hlt with ⟨hlt, -⟩ | ⟨hlt, -⟩ <;> omega
        · exact ⟨a, act', List.mem_of_mem_erase hmem,
            by simpa [_root_.Link.Calls.NdState.unsendableBase, _root_.Link.Calls.NdState.Moved, hat] using hlt⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    | dadNs t0 a opts ip icmp r w0 =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; subst ht
      replace hstep := LinkStep.dadNs_iff.mp hstep
      obtain ⟨d, m, hstep⟩ := hstep
      have htest := hstep.test_eq
      have hlt_tr := hstep.sent_lt
      have hm := hstep.missed
      obtain rfl := hstep.next
      refine ⟨hm_false m hm, ?_⟩
      intro hod; apply hcl.2.1; refine ⟨hod.1, ?_⟩
      rcases hod.2 with ⟨x, d', htx, hcas⟩ | h2 | h3 | ⟨sol, hsol, hany, hready, hlt⟩ | h5
      · left
        by_cases hxa : x = a
        · subst hxa; exfalso
          simp only [_root_.Link.Calls.NdState.setTest, ↓reduceIte,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.getD_some] at hcas
          have hmax_le := Nat.le_max_left (t0 + q.nd.vars.retransTimer) q.nd.retransChangedAt
          rcases hcas with ⟨_, hlt, -⟩ | ⟨_, hlt⟩
          · exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
              ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (max3_add_lt hlt).1)
          · exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
              ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (max_add_lt_left hlt))
        · have htx0 : q.nd.test x = some d' := by
            dsimp only [_root_.Link.Calls.NdState.test, _root_.Link.Calls.NdState.setTest] at htx ⊢
            rw [List.findSome?_map] at htx
            rw [← htx]; congr 1
            funext o; dsimp only [Function.comp_def]
            by_cases hoa : o.address = a
            · cases o.status <;> simp [hoa, Ne.symm hxa]
            · simp [hoa]
          refine ⟨x, d', htx0, ?_⟩
          simp only [_root_.Link.Calls.NdState.setTest, hxa, ↓reduceIte,
            _root_.Link.Calls.NdState.dadRetryAt] at hcas ⊢
          exact hcas
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · right; right; right; left
        refine ⟨sol, hsol, ?_, hready, hlt⟩
        simp only [_root_.Link.Calls.NdState.setTest, List.any_map] at hany
        rw [List.any_eq_true] at hany ⊢
        obtain ⟨o, ho, hp⟩ := hany
        refine ⟨o, ho, ?_⟩
        by_cases hoa : o.address = a
        · cases hst : o.status <;> simpa [Function.comp_def, hoa, hst] using hp
        · simpa [Function.comp_def, hoa] using hp
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    | rs t0 opts ip icmp r w0 =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; subst ht
      replace hstep := LinkStep.rs_iff.mp hstep
      obtain ⟨m, hstep⟩ := hstep
      have hm := hstep.missed
      obtain rfl := hstep.next
      exact ⟨hm_false m hm, hcl.2.1⟩
    | send6 _ _ _ _ _ | bareIpOut _ =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ha
    | arpResolutionFailed _ | ipv6DisabledDrop _ _ | tick _ | nd _ _ _ _ _ _ _ _ | dropUnresolvedNa _ _
    | expireUnresolvedAnycastNa _ _ | retargetNa _ _ | evict _ _ _ | nsUnsendable _ _ _ | nsEnds _ _ | dadEnd _ _ | nud _ _ _ _
    | resolve _ _ | collect _ _ | collectDest _ | collectRouter _ _
    | routerExpires _ _ | age _ _ _ | address4 _ | request _ _ _ _ | confirm _ _
    | queryReport _ _ | queryParameters _ | sendRefused _ _ _ | deviceRefusedSend _ _ _
    | deviceRefusedOwn _ _ | up _ | bareIpIn _ _ =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hd
  exact cleanAt_of_not_overdue inv' (le_of_eq hs'_now) hclean_nd.1 hclean_nd.2

/-- Under `StateInv c s q`, `(q.nd.own.map (·.address)).Nodup`. -/
theorem own_nodup_of_stateInv {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    (q.nd.own.map (·.address)).Nodup := by
  rw [inv.own_eq]
  have hnd := inv.own_nodup
  generalize s.nd.own.val.take s.nd.own_len.val = xs at hnd ⊢
  induction xs with
  | nil => simp
  | cons o os ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih' := ih hnd.2
    cases hs : o.state <;> simp only [List.filterMap_cons, hs]
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨o', ho', haddr⟩ := hmem
      rw [List.mem_filterMap] at ho'
      obtain ⟨x, hx, hfx⟩ := ho'
      apply hnd.1
      rw [List.mem_map]
      refine ⟨x, hx, ?_⟩
      cases hxs : x.state <;> simp only [hxs, Option.some.injEq, reduceCtorEq] at hfx
      · subst hfx; exact ip6Of_inj haddr
      · subst hfx; exact ip6Of_inj haddr
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih'⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨o', ho', haddr⟩ := hmem
      rw [List.mem_filterMap] at ho'
      obtain ⟨x, hx, hfx⟩ := ho'
      apply hnd.1
      rw [List.mem_map]
      refine ⟨x, hx, ?_⟩
      cases hxs : x.state <;> simp only [hxs, Option.some.injEq, reduceCtorEq] at hfx
      · subst hfx; exact ip6Of_inj haddr
      · subst hfx; exact ip6Of_inj haddr
    · exact ih'

/-- Every entry `(x, act) ∈ q.nd.owedNs` matches `q.nd.cache x`'s reachability state,
and every un-owed INCOMPLETE/PROBE entry satisfies `since ≤ unsendableBase`. -/
def OwedNsMatchesCache (n : _root_.Link.Calls.NdState) : Prop :=
  (∀ x act, (x, act) ∈ n.owedNs →
    ∃ en, n.cache x = some en ∧
      ((act = .multicastNs ∧ en.reach = .incomplete) ∨
       (act = .unicastNs ∧ en.reach = .probe))) ∧
  (∀ a en, n.cache a = some en → (en.reach = .incomplete ∨ en.reach = .probe) →
    (a, .multicastNs) ∉ n.owedNs → (a, .unicastNs) ∉ n.owedNs →
    n.since a ≤ n.unsendableBase a)

theorem owedNsMatchesCache_of_stateInv {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    OwedNsMatchesCache q.nd := by
  refine ⟨?_, ?_⟩
  · intro x act hmem
    have hmem_f := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hmem_f
    obtain ⟨n, hn_mem, hfn⟩ := hmem_f
    by_cases hnz : n.address = 0#u128
    · simp [hnz] at hfn
    · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
      simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hfn
      have hlive : n.failed = false := by
        cases hfailed : n.failed with
        | false => rfl
        | true =>
          have hnone := (inv.cache_failed n hn_mem hnz hfailed).2.1
          simp [hnone, readSolicit] at hfn
      have hcf := inv.cache_fields n hn_mem hnz
      have hcache_n : q.nd.cache (ip6Of n.address) = some (readEntry n.entry) := by
        rw [inv.cache_eq]
        obtain ⟨i, hi, hn_eq⟩ := List.getElem_of_mem hn_mem
        have hsplit : s.nd.cache.val = s.nd.cache.val.take i ++ n :: s.nd.cache.val.drop (i + 1) := by
          rw [← hn_eq, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
        have hnone : (s.nd.cache.val.take i).find?
            (fun y => y.address != 0#u128 && decide (ip6Of y.address = ip6Of n.address)) = none := by
          rw [List.find?_eq_none]
          intro y hy
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
          have hj_lt : j < i := by rw [List.length_take] at hj; omega
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
          intro hyz hip
          have hgy : s.nd.cache.val[j]? = some ((s.nd.cache.val.take i)[j]'hj) := by
            rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
          have hgi : s.nd.cache.val[i]? = some n := by
            rw [List.getElem?_eq_getElem hi, hn_eq]
          exact inv.cache_nodup j i (by omega) (by omega) (by omega) _ _ hgy hgi
            hyz hnz (ip6Of_inj hip)
        rw [hsplit, List.find?_append, hnone]
        simp [hnz, hlive]
      cases hwn : n.want_ns with
      | Nothing => rw [hwn] at hfn; cases hfn
      | Multicast =>
        rw [hwn] at hfn; simp only [readSolicit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfn
        obtain ⟨rfl, rfl⟩ := hfn
        have hr := hcf.multicast_incomplete hwn
        exact ⟨readEntry n.entry, hcache_n, Or.inl ⟨rfl, by simp [readEntry, readReach, hr]⟩⟩
      | Unicast =>
        rw [hwn] at hfn; simp only [readSolicit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfn
        obtain ⟨rfl, rfl⟩ := hfn
        have hne_inc := hcf.unicast_resolved hwn
        have hreach := (hcf.want_ns_sent (by rw [hwn]; intro hc; cases hc)).2
        have hprobe : n.entry.reach = .Probe := hreach.resolve_left hne_inc
        exact ⟨readEntry n.entry, hcache_n, Or.inr ⟨rfl, by simp [readEntry, readReach, hprobe]⟩⟩
  · intro a en hca hr hnm hnu
    rw [inv.cache_eq] at hca
    cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
    | none => simp [hf] at hca
    | some nb =>
      rw [hf] at hca
      have hnb := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      obtain ⟨hnz, ha_eq⟩ := hp
      cases hfl : nb.failed with
      | true => simp [hfl] at hca
      | false =>
        simp only [Option.bind_some, hfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hca
        have hwn : nb.want_ns = .Nothing := by
          cases hw : nb.want_ns with
          | Nothing => rfl
          | Multicast =>
            exfalso; apply hnm; apply inv.owedNs_perm.mem_iff.mpr
            rw [List.mem_filterMap]
            exact ⟨nb, hnb, by simp [beq_false_of_ne hnz, hw, readSolicit, ha_eq]⟩
          | Unicast =>
            exfalso; apply hnu; apply inv.owedNs_perm.mem_iff.mpr
            rw [List.mem_filterMap]
            exact ⟨nb, hnb, by simp [beq_false_of_ne hnz, hw, readSolicit, ha_eq]⟩
        have hr_n : nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Probe := by
          cases hnr : nb.entry.reach <;> simp [← hca, readEntry, readReach, hnr] at hr ⊢
        have hcu := inv.cache_unsendable nb hnb hnz hfl
        obtain ⟨hpos, hsp⟩ := hcu.idle_since_eq hr_n hwn
        obtain ⟨t0, hsp0, hlast⟩ := hcu.sent_pos_spaced hpos
        rw [hsp] at hsp0; obtain rfl := When.At.inj hsp0
        have n_cf := inv.cache_fields nb hnb hnz
        unfold _root_.Link.Calls.NdState.unsendableBase
        rw [← ha_eq, ← n_cf.sent_eq hfl, ← n_cf.since_eq hfl hwn, hlast]
        simp only [hpos, ↓reduceIte]
        exact le_rfl

end LinkLayerTop
