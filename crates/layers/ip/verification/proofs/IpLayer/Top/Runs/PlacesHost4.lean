import IpLayer.Top.Runs.OneWayHost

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

/-- Each message owed that a check passes keeps its octets, and so its place. -/
private theorem placed_rechecked {drawn : List Ipv4Datagram} {which : Bool → Bool} {begun : Bool}
    {owed owed' : List StackBoundary.Frame}
    {picked picked' : List (Option Nat)} (checked : Rechecked c₀ pick st which begun owed picked owed' picked') :
    ∀ {waiting}, List.Forall₂ (Placed4 ipChoices drawn) owed waiting →
      picked'.length = owed'.length ∧ List.Forall₂ (Placed4 ipChoices drawn) owed'
        (keptWaiting (fun f => which (frameKey f).ipv6 = true → st.SourceKept c₀ pick st.clock f ∧
          ∃ hop, OwedHop (st.hostConfig c₀) (st.FirstHopAt c₀ pick st.clock (frameKey f)) begun f hop) owed waiting) := by
  induction checked with
  | nil => rintro _ ⟨⟩; exact ⟨rfl, .nil⟩
  | other not _ ih =>
    rintro _ (_ | ⟨placed, rest⟩)
    rw [keptWaiting_cons_pos (by simp [not])]
    exact ⟨congrArg (· + 1) (ih rest).1, .cons placed (ih rest).2⟩
  | goes _ source hops _ ih =>
    rintro _ (_ | ⟨placed, rest⟩)
    rw [keptWaiting_cons_pos fun _ => ⟨source, _, hops⟩]
    exact ⟨congrArg (· + 1) (ih rest).1, .cons (placed4_bytes rfl placed) (ih rest).2⟩
  | ends is gone _ ih =>
    rintro _ (_ | ⟨_, rest⟩)
    rw [keptWaiting_cons_neg fun stays => gone.elim (· (stays is).1) (· (stays is).2)]
    exact ih rest

/-- A check of all the owed messages keeps the places of those it passes. -/
private theorem placed_recheckedAll {drawn : List Ipv4Datagram} {which : Bool → Bool} {owed owed' : List StackBoundary.Frame}
    {picked picked' : List (Option Nat)} (checked : RecheckedAll c₀ pick st which owed picked owed' picked')
        {waiting : List (Option Nat)}
    (inv : List.Forall₂ (Placed4 ipChoices drawn) owed waiting) :
    picked'.length = owed'.length ∧ List.Forall₂ (Placed4 ipChoices drawn) owed'
      (eachWaiting (fun begun f => which (frameKey f).ipv6 = true → st.SourceKept c₀ pick st.clock f ∧
        ∃ hop, OwedHop (st.hostConfig c₀) (st.FirstHopAt c₀ pick st.clock (frameKey f)) begun f hop) owed waiting) := by
  obtain ⟨_, _, _, _, front, behind, rfl, rfl⟩ := checked
  rw [← List.takeWhile_append_dropWhile (p := laterFragment) (l := owed)] at inv
  have one := placed_rechecked front (List.forall₂_take_append _ _ _ inv.flip).flip
  have two := placed_rechecked behind (List.forall₂_drop_append _ _ _ inv.flip).flip
  exact ⟨by simp [one.1, two.1], List.rel_append one.2 two.2⟩

private theorem keptWaiting_append {P : StackBoundary.Frame → Prop} {front behind : List StackBoundary.Frame}
    {first rest : List (Option Nat)} (sizes : first.length = front.length) :
    keptWaiting P (front ++ behind) (first ++ rest) = keptWaiting P front first ++ keptWaiting P behind rest := by
  simp [keptWaiting, List.zip_append sizes.symm]

/-- Two rules one after the other keep what both keep. -/
private theorem keptWaiting_and (P : StackBoundary.Frame → Bool) (Q : StackBoundary.Frame → Prop) :
    ∀ (owed : List StackBoundary.Frame) (waiting : List (Option Nat)), waiting.length = owed.length →
      (keptWaiting (P · = true) owed waiting).length = (owed.filter P).length ∧
      keptWaiting Q (owed.filter P) (keptWaiting (P · = true) owed waiting) = keptWaiting (fun f => P f = true ∧ Q f) owed waiting
  | [], _, _ => by simp [keptWaiting]
  | f :: owed, _ :: waiting, sizes => by
    have ⟨long, same⟩ := keptWaiting_and P Q owed waiting (Nat.succ.inj sizes)
    by_cases first : P f = true
    · rw [keptWaiting_cons_pos first, List.filter_cons_of_pos first]
      refine ⟨congrArg (· + 1) long, ?_⟩
      by_cases second : Q f
      · rw [keptWaiting_cons_pos second, keptWaiting_cons_pos ⟨first, second⟩, same]
      · rw [keptWaiting_cons_neg second, keptWaiting_cons_neg fun both => second both.2, same]
    · rw [keptWaiting_cons_neg first, List.filter_cons_of_neg first, keptWaiting_cons_neg fun both => first both.1]
      exact ⟨long, same⟩

/-- A rule on the way of a message, and then a check of all that are left, keep what both keep. -/
private theorem eachWaiting_and {owed : List StackBoundary.Frame} (way : OneWay owed) {P : StackBoundary.Frame → Bool}
    (alike : ∀ f g, wayOf f = wayOf g → P f = P g) (Q : Bool → StackBoundary.Frame → Prop) {waiting : List (Option Nat)}
    (sizes : waiting.length = owed.length) :
    eachWaiting Q (owed.filter P) (keptWaiting (P · = true) owed waiting) = eachWaiting (fun begun f => P f = true ∧ Q begun f) owed
        waiting := by
  obtain ⟨front, behind⟩ := way.filter_front alike
  have cut := List.takeWhile_append_dropWhile (p := laterFragment) (l := owed)
  have total := congrArg List.length cut
  rw [List.length_append] at total
  have one := keptWaiting_and P (Q true) (owed.takeWhile laterFragment) (waiting.take (owed.takeWhile laterFragment).length)
    (by rw [List.length_take]; omega)
  have two := keptWaiting_and P (Q false) (owed.dropWhile laterFragment) (waiting.drop (owed.takeWhile laterFragment).length)
    (by rw [List.length_drop]; omega)
  have split := keptWaiting_append (P := (P · = true)) (front := owed.takeWhile laterFragment)
      (behind := owed.dropWhile laterFragment)
    (first := waiting.take (owed.takeWhile laterFragment).length) (rest := waiting.drop (owed.takeWhile laterFragment).length)
    (by rw [List.length_take]; omega)
  rw [cut, List.take_append_drop] at split
  unfold eachWaiting
  dsimp only
  rw [front, behind, split, List.take_left' one.1, List.drop_left' one.1, one.2, two.2]

/-- One rule for every message keeps the same, begun or not. -/
private theorem eachWaiting_same {P : StackBoundary.Frame → Prop} {owed : List StackBoundary.Frame} {waiting : List (Option Nat)}
    (sizes : waiting.length = owed.length) : eachWaiting (fun _ => P) owed waiting = keptWaiting P owed waiting := by
  have cut := List.takeWhile_append_dropWhile (p := laterFragment) (l := owed)
  have total := congrArg List.length cut
  rw [List.length_append] at total
  conv_rhs => rw [← cut, ← List.take_append_drop (owed.takeWhile laterFragment).length waiting]
  exact (keptWaiting_append (by rw [List.length_take]; omega)).symm

private theorem keptWaiting_all {P : StackBoundary.Frame → Prop} (all : ∀ f, P f) {owed : List StackBoundary.Frame}
    {waiting : List (Option Nat)} (places : owed.length = waiting.length) : keptWaiting P owed waiting = waiting := by
  simp [keptWaiting, all, List.map_snd_zip places.ge]

/-- The clock moves, and the messages it leaves keep their places. -/
private theorem placed_clock {now : Nat} (moved : ClockMoved c₀ pick st now st') (sizes : st.picked.length = st.q.owed.length)
    (inv : List.Forall₂ (Placed4 ipChoices a.drawn) st.q.owed a.waiting) : st'.picked.length = st'.q.owed.length ∧
      List.Forall₂ (Placed4 ipChoices a.drawn) st'.q.owed (keptWaiting (st.SourceKept c₀ pick st'.clock) st.q.owed a.waiting) := by
  exact ⟨by subst moved; simp, places4_filter _ (moved.owed sizes) inv⟩

/-- A clock that moved, and then a check of every message owed. -/
private theorem placed_moved {st₁ st₂ : IpHost} {now : Nat} {owed : List StackBoundary.Frame} {picked : List (Option Nat)}
    (inv : PlacedHost4 st a) (way : OneWay st.q.owed) (moved : ClockMoved c₀ pick st now st₁)
    (checked : RecheckedAll c₀ pick st₂ (fun _ => true) st₁.q.owed st₁.picked owed picked) :
    picked.length = owed.length ∧ List.Forall₂ (Placed4 ipChoices a.drawn) owed
      (eachWaiting (fun begun f => st.SourceKept c₀ pick st₁.clock f ∧ st₂.SourceKept c₀ pick st₂.clock f ∧
        ∃ hop, OwedHop (st₂.hostConfig c₀) (st₂.FirstHopAt c₀ pick st₂.clock (frameKey f)) begun f hop) st.q.owed a.waiting) := by
  classical
  have checked := placed_recheckedAll checked (placed_clock moved inv.1 inv.2).2
  have both := eachWaiting_and way (P := fun f => decide (st.SourceKept c₀ pick st₁.clock f))
      (fun f g path => by simp [sourceKept_way path])
    (fun begun f => st₂.SourceKept c₀ pick st₂.clock f ∧
      ∃ hop, OwedHop (st₂.hostConfig c₀) (st₂.FirstHopAt c₀ pick st₂.clock (frameKey f)) begun f hop) inv.2.length_eq.symm
  simp only [decide_eq_true_eq] at both
  rw [moved.owed inv.1] at checked
  simpa only [forall_const, both] using checked

/-- The other events owe nothing: the messages that go take their clocks with them. -/
private theorem otherStep_sizes {ev : Whole.Ev} (sizes : st.picked.length = st.q.owed.length)
    (step : OtherStep c₀ st ev st') :
    st'.picked.length = st'.q.owed.length := by
  obtain ⟨settings, ordinary, _, none_, may, q', step, rfl⟩ := step
  cases ev with
  | outTooBig =>
    obtain ⟨_, queue, _, _, rfl⟩ := step
    have fewer := (List.dropWhile_suffix laterFragment (l := ‹List StackBoundary.Frame›)).length_le
    simp [queue, sizes]; omega
  | linkUnreachable hop =>
    obtain ⟨-, _, -, rfl⟩ := step
    conv_rhs => rw [← List.map_fst_zip (l₁ := st.q.owed) (l₂ := st.picked) sizes.ge]
    simp [List.filter_map, Function.comp_def]
  | linkMtu | linkAddress | setGateway4 => exact absurd trivial ordinary
  | setLoopback | setReassemblyTimeout => exact absurd trivial settings
  | out | outUnsent | expireReasm4 | setAnyIp | setAcquiring4 => exact may.elim
  | refused => exact step.elim
  | _ =>
    first
    | (cases none_; done)
    | (simp only [Whole.Step, Whole.Aged] at step; grind)

private theorem PathStep.places {ev : Whole.Ev} (step : PathStep asked c₀ pick st ev st') (inv : PlacedHost4 st a) :
    PlacedHost4 st' (a.next (st.hosts c₀) ipChoices st.q ev st'.q) := by
  obtain ⟨sizes, places⟩ := inv
  obtain ⟨_, _, _, ⟨step, _⟩ | ⟨_, _, q', _, mended, rfl⟩⟩ := step
  · obtain ⟨_, ordinary, _, _, q', _, _, _, _, rule, rfl, owes, clocks, _⟩ := step
    refine ⟨by rw [owes, clocks]; simp [sizes], ?_⟩
    rcases rule with ⟨_, one, rfl⟩ | ⟨rfl, back⟩
    · cases error : hasTakenRule ev with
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

/-- A message that the memory refused draws no Identification. -/
private theorem Loses.places {lost : Lost} {no : Machines.Storage.Refusal} (loses : Loses asked c₀ pick st no lost st')
    (inv : PlacedHost4 st a) : PlacedHost4 st' (a.next (st.hosts c₀) ipChoices st.q (.refused lost no) st'.q) := by
  cases lost with
  | completed => obtain ⟨⟨_, rfl | rfl, went⟩, -⟩ := loses <;> exact went.places inv
  | answer | ended => obtain ⟨-, -, -, rfl⟩ := loses; exact inv
  | handedBack => obtain ⟨-, -, -, -, rfl⟩ := loses; exact inv

/-- **Every step of the running host keeps the places.** -/
theorem placesHost4_step {ev : Event} (step : Step asked c₀ pick st ev st') (inv : PlacedHost4 st a) (way : OneWay st.q.owed) :
    PlacedHost4 st' (st.draws4 c₀ pick ev st' a) := by
  classical
  obtain ⟨sizes, places⟩ := inv
  cases ev with
  | clock =>
    have moved := placed_clock step sizes places
    refine ⟨moved.1, ?_⟩
    simp only [Places4, IpHost.draws4, eachWaiting_same places.length_eq.symm]
    exact moved.2
  | host ev =>
    cases ev with
    | refused => exact Loses.places step ⟨sizes, places⟩
    | _ =>
      obtain step | step := step
      · exact step.places ⟨sizes, places⟩
      · refine ⟨otherStep_sizes sizes step, ?_⟩
        obtain ⟨_, ordinary, _, _, _, _, one, rfl⟩ := step
        exact places4_plain ordinary (.of_step one) places
  | redirect k =>
    obtain ⟨_, _, _, st₁, took, rfl⟩ := step
    have same : PlacedHost4 st₁ a := by
      rcases took with ⟨_, _, _, moved, moves, rfl⟩ | ⟨_, rfl⟩
      · refine ⟨by simp, places4_bytes places ?_⟩
        have same : List.Forall₂ (fun f g => g.bytes = f.bytes) ((st.q.owed.zip st.picked).map Prod.fst)
            (((st.q.owed.zip st.picked).takeWhile (laterFragment ·.1) ++ moved).map Prod.fst) := by
          conv => enter [2, 2]; rw [← List.takeWhile_append_dropWhile (p := (laterFragment ·.1)) (l := st.q.owed.zip st.picked)]
          refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
          exact List.rel_append (R := fun before after : StackBoundary.Frame × Option Nat => after.1.bytes = before.1.bytes)
              (List.forall₂_same.mpr fun _ _ => rfl)
            (moves.imp fun _ _ => redirectMoves_bytes)
        rwa [List.map_fst_zip sizes.ge] at same
      · exact ⟨sizes, places⟩
    cases k <;> exact same
  | left =>
    obtain ⟨_, _, _, _, queue, clocks, _, _, _, _, _, _, _, _, rfl⟩ := step
    exact ⟨by simpa [queue, clocks] using sizes, places4_tail queue (draws4_out_prefix _ _).1 (draws4_out_waiting _ _) places⟩
  | leftUnsent =>
    obtain ⟨_, _, _, _, queue, clocks, _, _, _, _, _, _, _, _, rfl⟩ := step
    refine ⟨?_, places4_drop (a := a) ⟨_, queue, rfl⟩ places⟩
    have fewer := (List.dropWhile_suffix laterFragment (l := ‹List StackBoundary.Frame›)).length_le
    simp [queue, clocks] at sizes ⊢
    omega
  | reportLeft =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := step
    exact ⟨sizes, places4_grow rfl (draws4_send_prefix _ _).1 (draws4_send_waiting _ _) places⟩
  | reportUnsent => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := step; exact ⟨sizes, places⟩
  | ends4 =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := step
    exact ⟨by simp [sizes], places4_owe rfl places⟩
  | reported =>
    obtain ⟨_, ⟨quiet, rfl⟩ | ⟨six, _, _, reports, checked, rfl⟩⟩ := step
    · refine ⟨sizes, ?_⟩
      simp only [Places4, IpHost.draws4, quiet, false_implies]
      rw [eachWaiting_same places.length_eq.symm, keptWaiting_all (fun _ => trivial) places.length_eq]
      exact places
    · have checked := placed_recheckedAll checked places
      refine ⟨checked.1, ?_⟩
      simp only [Places4, IpHost.draws4]
      simp only [show (∃ six, ReportedSix st.q.six _ six) = True from eq_true ⟨six, reports⟩, forall_const]
      exact checked.2
  | sizes6 => obtain ⟨rfl, _⟩ := step; exact ⟨sizes, places⟩
  | called ev =>
    cases ev with
    | configure =>
      obtain ⟨_, _, _, moved, _, _, _, _, _, checked, rfl⟩ := step
      have kept := placed_moved ⟨sizes, places⟩ way moved checked
      exact kept
    | anyIp =>
      obtain ⟨_, _, _, moved, checked, rfl⟩ := step
      have kept := placed_moved ⟨sizes, places⟩ way moved checked
      exact kept
    | group => obtain ⟨_, _, _, rfl⟩ := step; exact ⟨sizes, places⟩
    | configureRefused => obtain ⟨_, rfl⟩ := step; exact ⟨sizes, places⟩
    | timeout => obtain ⟨_, rfl⟩ := step; split <;> exact ⟨sizes, places⟩
    | loopback | acquiring => subst step; exact ⟨sizes, places⟩

/-- **After every run of the running host** each message owed has its place: an IPv4 one that of its own draw. -/
theorem placesHost4_runs {log : List Event} {p : IpHost × Draws4}
    (runs : Rfc.Runs (StartsDraws4 c₀ room) (StepDraws4 asked c₀ pick) log p) : PlacedHost4 p.1 p.2 := by
  suffices kept : PlacedHost4 p.1 p.2 ∧ OneWay p.1.q.owed from kept.1
  induction runs with
  | nil start =>
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, clocks, initial, _⟩, none_⟩ := start
    unfold PlacedHost4 Places4
    rw [clocks, initial.2.1, none_]
    exact ⟨⟨rfl, .nil⟩, List.isChain_nil⟩
  | snoc _ step ih => exact ⟨step.2.1 ▸ placesHost4_step step.1 ih.1 ih.2, oneWay_step step.1 ih.1.1 ih.2⟩

end IpLayerAcceptance.Runs
