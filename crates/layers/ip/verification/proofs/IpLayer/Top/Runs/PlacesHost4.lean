import IpLayer.Top.Runs.Places4
import LayerIpAcceptance.Runs.Form

/-! # Every message the running host owes has the place of its own draw

The same as `routedPlaces4_runs`, for the host of the RFC rules (`IpLayerAcceptance.Runs`): after every run each IPv4
message owed has the place it drew at (`placesHost4_runs`), whatever clauses are asked. -/

open Aeneas.Std fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false

namespace IpLayerAcceptance.Runs

variable {c₀ : Config} {pick : RoutePick} {asked : Clauses} {room : Room} {st st' : IpHost} {a : Draws4}

/-- Each message owed has the clock its hop was found at, and its place in the record. -/
def PlacedHost4 (st : IpHost) (a : Draws4) : Prop :=
  st.picked.length = st.q.owed.length ∧ Places4 ipChoices st.q a

/-- Messages dropped by a rule on the message leave with their clocks and places. -/
private theorem placed_filter {drawn : List Ipv4Datagram} {owed : List StackBoundary.Frame} {picked : List (Option Nat)}
    {waiting : List (Option Nat)} (stays : StackBoundary.Frame → Prop) [DecidablePred stays]
    (sizes : picked.length = owed.length) (inv : List.Forall₂ (Placed4 ipChoices drawn) owed waiting) :
    let left := (owed.zip picked).filter fun e => decide (stays e.1)
    (left.map Prod.snd).length = (left.map Prod.fst).length ∧
      List.Forall₂ (Placed4 ipChoices drawn) (left.map Prod.fst) (keptWaiting stays owed waiting) := by
  refine ⟨by simp, ?_⟩
  induction inv generalizing picked with
  | nil => exact .nil
  | @cons f _ _ _ placed _ ih =>
    cases picked with
    | nil => cases sizes
    | cons _ picked =>
      have ih := ih (Nat.succ.inj sizes)
      by_cases passes : stays f
      · rw [keptWaiting_cons_pos passes]; simpa [passes] using List.Forall₂.cons placed ih
      · rw [keptWaiting_cons_neg passes]; simpa [passes] using ih

/-- A check of the owed messages keeps the places of those it passes. -/
private theorem placed_rechecked {drawn : List Ipv4Datagram} {which : Bool → Bool} {owed owed' : List StackBoundary.Frame}
    {picked picked' : List (Option Nat)} (checked : Rechecked c₀ pick st which owed picked owed' picked') :
    ∀ {waiting}, List.Forall₂ (Placed4 ipChoices drawn) owed waiting →
      picked'.length = owed'.length ∧ List.Forall₂ (Placed4 ipChoices drawn) owed'
        (keptWaiting (fun f => which (frameKey f).ipv6 = true →
          st.SourceKept c₀ pick st.clock f ∧ ∃ hop, st.FirstHopAt c₀ pick st.clock (frameKey f) hop) owed waiting) := by
  induction checked with
  | nil => rintro _ ⟨⟩; exact ⟨rfl, .nil⟩
  | other not _ ih =>
    rintro _ (_ | ⟨placed, rest⟩)
    rw [keptWaiting_cons_pos (by simp [not])]
    exact ⟨congrArg (· + 1) (ih rest).1, .cons placed (ih rest).2⟩
  | goes _ source first _ ih =>
    rintro _ (_ | ⟨placed, rest⟩)
    rw [keptWaiting_cons_pos fun _ => ⟨source, _, first⟩]
    exact ⟨congrArg (· + 1) (ih rest).1, .cons (placed4_bytes rfl placed) (ih rest).2⟩
  | ends is gone _ ih =>
    rintro _ (_ | ⟨_, rest⟩)
    rw [keptWaiting_cons_neg fun stays => gone.elim (· (stays is).1) (· (stays is).2)]
    exact ih rest

/-- Two rules one after the other keep what both keep. -/
private theorem keptWaiting_and (P Q : StackBoundary.Frame → Prop) [DecidablePred P] :
    ∀ (owed : List StackBoundary.Frame) (picked waiting : List (Option Nat)), picked.length = owed.length →
      waiting.length = owed.length →
      keptWaiting Q (((owed.zip picked).filter fun e => decide (P e.1)).map Prod.fst) (keptWaiting P owed waiting) =
        keptWaiting (fun f => P f ∧ Q f) owed waiting
  | [], _, _, _, _ => by simp [keptWaiting]
  | f :: owed, _ :: picked, _ :: waiting, clocks, places => by
    have ih := keptWaiting_and P Q owed picked waiting (Nat.succ.inj clocks) (Nat.succ.inj places)
    by_cases first : P f
    · by_cases second : Q f
      · simp only [List.zip_cons_cons, List.filter_cons, first, decide_true, ↓reduceIte, List.map_cons,
          keptWaiting_cons_pos first, keptWaiting_cons_pos second,
          keptWaiting_cons_pos (P := fun f => P f ∧ Q f) ⟨first, second⟩, ih]
      · simp only [List.zip_cons_cons, List.filter_cons, first, decide_true, ↓reduceIte, List.map_cons,
          keptWaiting_cons_pos first, keptWaiting_cons_neg second,
          keptWaiting_cons_neg (P := fun f => P f ∧ Q f) (fun both => second both.2), ih]
    · simpa [first, keptWaiting_cons_neg first,
        keptWaiting_cons_neg (P := fun f => P f ∧ Q f) (fun both => first both.1)] using ih

private theorem keptWaiting_all {P : StackBoundary.Frame → Prop} (all : ∀ f, P f) {owed : List StackBoundary.Frame}
    {waiting : List (Option Nat)} (places : owed.length = waiting.length) : keptWaiting P owed waiting = waiting := by
  simp [keptWaiting, all, List.map_snd_zip places.ge]

/-- A clock that moved, and then a check of every message owed. -/
private theorem placed_moved {st₁ : IpHost} {now : Nat} {owed : List StackBoundary.Frame} {picked : List (Option Nat)}
    (inv : PlacedHost4 st a) (moved : ClockMoved c₀ pick st now st₁) {st₂ : IpHost}
    (checked : Rechecked c₀ pick st₂ (fun _ => true) st₁.q.owed st₁.picked owed picked) :
    picked.length = owed.length ∧ List.Forall₂ (Placed4 ipChoices a.drawn) owed
      (keptWaiting (fun f => st.SourceKept c₀ pick st₁.clock f ∧ st₂.SourceKept c₀ pick st₂.clock f ∧
        ∃ hop, st₂.FirstHopAt c₀ pick st₂.clock (frameKey f) hop) st.q.owed a.waiting) := by
  classical
  subst moved
  have checked := placed_rechecked checked (placed_filter _ inv.1 inv.2).2
  rw [keptWaiting_and _ _ _ _ _ inv.1 inv.2.length_eq.symm] at checked
  simpa only [forall_const] using checked

/-- The other events owe nothing: the messages that go take their clocks with them. -/
private theorem otherStep_sizes {ev : Whole.Ev} (sizes : st.picked.length = st.q.owed.length)
    (step : OtherStep c₀ st ev st') :
    st'.picked.length = st'.q.owed.length := by
  obtain ⟨settings, ordinary, _, none_, may, q', step, rfl⟩ := step
  cases ev with
  | outTooBig => obtain ⟨_, queue, _, _, rfl⟩ := step; simp [queue, sizes]
  | linkUnreachable hop =>
    obtain ⟨_, _, rfl⟩ := step
    conv_rhs => rw [← List.map_fst_zip (l₁ := st.q.owed) (l₂ := st.picked) sizes.ge]
    simp [List.filter_map, Function.comp_def]
  | linkMtu | linkAddress | setGateway4 => exact absurd trivial ordinary
  | setLoopback | setReassemblyTimeout => exact absurd trivial settings
  | out | outUnsent | expireReasm4 | setAnyIp | setAcquiring4 => exact may.elim
  | _ =>
    first
    | (cases none_; done)
    | (simp only [Whole.Step, Whole.Aged] at step; grind)

/-- A Redirect moves the messages of its paths to another hop, and no octet changes. -/
private theorem redirectMoves_bytes {old : List RouteEntry} {k : PathKey} {gateway : List UInt8}
    {before after : StackBoundary.Frame × Option Nat} (moves : RedirectMoves c₀ pick st old k gateway before after) :
    after.1.bytes = before.1.bytes := by
  unfold RedirectMoves at moves
  dsimp only at moves
  split at moves
  · rw [moves]
  · split at moves
    · rcases moves with ⟨_, _, moves⟩ | ⟨_, moves⟩ <;> rw [moves]
    · rw [moves]

/-- **Every step of the running host keeps the places.** -/
theorem placesHost4_step {ev : Event} (step : Step asked c₀ pick st ev st') (inv : PlacedHost4 st a) :
    PlacedHost4 st' (st.draws4 c₀ pick ev st' a) := by
  classical
  obtain ⟨sizes, places⟩ := inv
  cases ev with
  | clock => subst step; exact placed_filter _ sizes places
  | host ev =>
    rcases step with ⟨_, _, _, ⟨step, _⟩ | ⟨_, _, q', _, mended, rfl⟩⟩ | step
    · obtain ⟨_, ordinary, _, _, q', _, _, _, _, rule, rfl, owes, clocks, _⟩ := step
      refine ⟨by rw [owes, clocks]; simp [sizes], ?_⟩
      rcases rule with ⟨_, one, rfl⟩ | ⟨rfl, back⟩
      · cases error : sendsError6 ev with
        | false =>
          have kept := places4_plain (H := st.hosts c₀) ordinary (.of_empty (takenStep_plain error one)) places
          exact places4_same kept ordinary rfl rfl rfl rfl
        | true =>
          have owed := takenStep_error_owed error one
          change Places4 _ _ (a.next _ _ _ _ _)
          rw [draws4_next_error error]
          exact places4_owe owed places
      · cases ev with
        | handBack6 => obtain ⟨rfl, _⟩ := back; exact places4_keep rfl places
        | _ => exact back.elim
    · cases ev with
      | recv6 _ _ out | completeReasm6 _ _ _ out =>
        cases out <;> first | exact mended.elim | (obtain ⟨rfl, _⟩ := mended; exact ⟨sizes, places⟩)
      | icmp6 => obtain ⟨rfl, _, rfl, _⟩ := mended; exact ⟨sizes, places⟩
      | reject6 => obtain ⟨rfl, rfl, _⟩ := mended; exact ⟨sizes, places⟩
      | _ => exact mended.elim
    · refine ⟨otherStep_sizes sizes step, ?_⟩
      obtain ⟨_, ordinary, _, _, _, _, one, rfl⟩ := step
      exact places4_plain ordinary (.of_step one) places
  | redirect k =>
    obtain ⟨_, _, _, st₁, took, rfl⟩ := step
    have same : PlacedHost4 st₁ a := by
      rcases took with ⟨_, _, _, moved, moves, rfl⟩ | ⟨_, rfl⟩
      · refine ⟨by simp, places4_bytes places ?_⟩
        have same : List.Forall₂ (fun f g => g.bytes = f.bytes) ((st.q.owed.zip st.picked).map Prod.fst)
            (moved.map Prod.fst) :=
          List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (moves.imp fun _ _ => redirectMoves_bytes))
        rwa [List.map_fst_zip sizes.ge] at same
      · exact ⟨sizes, places⟩
    cases k <;> exact same
  | left =>
    obtain ⟨_, _, _, _, queue, clocks, _, _, _, _, _, _, _, rfl⟩ := step
    exact ⟨by simpa [queue, clocks] using sizes,
      places4_tail queue (draws4_out_prefix _ _).1 (draws4_out_waiting _ _) places⟩
  | leftUnsent =>
    obtain ⟨_, _, _, _, queue, clocks, _, _, _, _, _, _, _, rfl⟩ := step
    exact ⟨by simpa [queue, clocks] using sizes, places4_tail (a := a) queue (List.prefix_refl _) rfl places⟩
  | ends4 =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := step
    exact ⟨by simp [sizes], places4_owe rfl places⟩
  | reported =>
    obtain ⟨_, ⟨quiet, rfl⟩ | ⟨six, _, _, reports, checked, rfl⟩⟩ := step
    · refine ⟨sizes, ?_⟩
      simp only [Places4, IpHost.draws4]
      rw [keptWaiting_all (fun _ six => absurd six quiet) places.length_eq]
      exact places
    · have checked := placed_rechecked checked places
      refine ⟨checked.1, ?_⟩
      simp only [Places4, IpHost.draws4]
      simp only [show (∃ six, ReportedSix st.q.six _ six) = True from eq_true ⟨six, reports⟩, forall_const]
      exact checked.2
  | sizes6 => obtain ⟨rfl, _⟩ := step; exact ⟨sizes, places⟩
  | called ev =>
    cases ev with
    | configure =>
      obtain ⟨_, _, _, moved, _, _, _, _, _, checked, rfl⟩ := step
      have kept := placed_moved ⟨sizes, places⟩ moved checked
      exact kept
    | anyIp =>
      obtain ⟨_, _, _, moved, checked, rfl⟩ := step
      have kept := placed_moved ⟨sizes, places⟩ moved checked
      exact kept
    | group =>
      obtain ⟨_, _, new, _, _, _, _, ⟨_, clocks, _⟩, same⟩ := step
      rw [same]
      refine ⟨by simp [clocks, sizes], places4_owe ?_ places⟩
      simp
    | configureRefused => obtain ⟨_, rfl⟩ := step; exact ⟨sizes, places⟩
    | timeout => obtain ⟨_, rfl⟩ := step; split <;> exact ⟨sizes, places⟩
    | loopback | acquiring => subst step; exact ⟨sizes, places⟩

/-- **After every run of the running host** each message owed has its place: an IPv4 one that of its own draw. -/
theorem placesHost4_runs {log : List Event} {p : IpHost × Draws4}
    (runs : Rfc.Runs (StartsDraws4 c₀ room) (StepDraws4 asked c₀ pick) log p) : PlacedHost4 p.1 p.2 := by
  induction runs with
  | nil start =>
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, clocks, initial, _⟩, none_⟩ := start
    unfold PlacedHost4 Places4
    rw [clocks, initial.2.1, none_]
    exact ⟨rfl, .nil⟩
  | snoc _ step ih => exact step.2.1 ▸ placesHost4_step step.1 ih

end IpLayerAcceptance.Runs
