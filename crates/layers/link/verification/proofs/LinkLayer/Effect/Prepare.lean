import FictionetLayerLink
import Library
import LinkLayer.Effect.DeferredNow
import LinkLayer.Effect.RequestHeader

/-! # `Link::prepare` (the `Layer` impl), the one place proofs read it

`prepare` advances the clock (`Link::advance`), runs the timers when they are
due, prunes the owed frames when there are any, answers nothing while the
layer below deferred a frame at the link's time, and otherwise answers the
header of the next frame: an ND frame when the timers are due, else an ARP
request when one is due (`PrepareAsk`), else the head owed frame, else nothing.

`PrepareRun` has one constructor per answer. Each states the calls the run
makes with the other translated functions, never the body's own `let`s or
`if`s. The clock-and-timers prefix every answer shares is `PrepareSettle`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The timers step of `prepare`: `discovery::Link::timers` when the link is
due (`now >= due`), else nothing. -/
inductive PrepareTimers (s1 : Link M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU → Prop
  | due {s2 : Link M A N O N6 R6 D6 Ow OU} :
      s1.now >= s1.due →
      discovery.Link.timers mem s1 s1.now = ok s2 →
      PrepareTimers s1 s2
  | early :
      ¬ (s1.now >= s1.due) →
      PrepareTimers s1 s1

/-- Pruning settles due timers and expires queued anycast advertisements. -/
theorem prune_owed_eq (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    discovery.Link.prune_owed mem s now = (do
      let settled ← if now ≥ s.due then discovery.Link.timers mem s now else ok s
      discovery.Link.expire_anycast_owed mem settled now) := rfl

/-- The prune step of `prepare`: `discovery::Link::prune_owed` when frames
are owed, else nothing. -/
inductive PreparePrune (s2 : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Link M A N O N6 R6 D6 Ow OU → Prop
  | owed {s3 : Link M A N O N6 R6 D6 Ow OU} :
      s2.owed_len > 0#usize →
      discovery.Link.prune_owed mem s2 now = ok s3 →
      PreparePrune s2 now s3
  | empty :
      ¬ (s2.owed_len > 0#usize) →
      PreparePrune s2 now s2

/-- The prefix every answer of `prepare` shares: the clock (`s1`), the timers
(`s2`), and the prune (`s3`). -/
structure PrepareSettle (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (s1 s2 s3 : Link M A N O N6 R6 D6 Ow OU) : Prop where
  advance : Link.advance mem s now = ok s1
  timers : PrepareTimers mem s1 s2
  prune : PreparePrune mem s2 s1.now s3

/-- The ARP step when no ND frame is ready: an
ARP request (`Link::request_header`) when one is due at `now`, else nothing. -/
inductive PrepareArp (now : U64) (t : Link M A N O N6 R6 D6 Ow OU) :
    Option (fictionet_core.layer.Header fictionet_interface_frames.Device) →
      Link M A N O N6 R6 D6 Ow OU → Prop
  | quiet :
      now < t.arp_due →
      PrepareArp now t none t
  | request {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
      {s' : Link M A N O N6 R6 D6 Ow OU} :
      ¬ (now < t.arp_due) →
      Link.request_header mem t = ok (header, s') →
      PrepareArp now t header s'

/-- What `prepare_ask` leaves while the layer below deferred a frame at the
link's time: the link, except when the timers were due and ND had no frame:
then the next deadline is stored first, as without a deferral. -/
inductive PrepareHeld (s3 : Link M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU → Prop
  /-- An ND frame would be offered. -/
  | nd {len : Usize} :
      s3.now >= s3.due →
      discovery.Link.nd_ready_len mem s3 s3.now = ok len →
      len > 0#usize →
      PrepareHeld s3 s3
  /-- The timers were due and ND had no frame: the next deadline is stored. -/
  | due {len : Usize} {due : U64} :
      s3.now >= s3.due →
      discovery.Link.nd_ready_len mem s3 s3.now = ok len →
      ¬ (len > 0#usize) →
      discovery.Link.next_due mem s3 = ok due →
      PrepareHeld s3 { s3 with due := due }
  /-- The timers were not due. -/
  | idle :
      ¬ (s3.now >= s3.due) →
      PrepareHeld s3 s3

/-- What the host itself asks with first (`Link::prepare_ask`), while the
layer below deferred nothing. -/
inductive PrepareAsk (s3 : Link M A N O N6 R6 D6 Ow OU) :
    Option (fictionet_core.layer.Header fictionet_interface_frames.Device) →
      Link M A N O N6 R6 D6 Ow OU → Prop
  /-- The timers are due and ND has a frame of `len > 0` octets. -/
  | nd {len : Usize} :
      s3.now >= s3.due →
      discovery.Link.nd_ready_len mem s3 s3.now = ok len →
      len > 0#usize →
      PrepareAsk s3 (some { len, requested := (), least := 0#usize }) s3
  /-- The timers are due and ND has no frame: the next deadline is stored and
  the ARP step answers. -/
  | due {t : Link M A N O N6 R6 D6 Ow OU} {len : Usize} {due : U64}
      {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} :
      s3.now >= s3.due →
      discovery.Link.nd_ready_len mem s3 s3.now = ok len →
      ¬ (len > 0#usize) →
      discovery.Link.next_due mem s3 = ok due →
      PrepareArp mem s3.now { s3 with due := due } header t →
      PrepareAsk s3 header t
  /-- The timers are not due: the ARP step answers. -/
  | idle {t : Link M A N O N6 R6 D6 Ow OU}
      {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} :
      ¬ (s3.now >= s3.due) →
      PrepareArp mem s3.now s3 header t →
      PrepareAsk s3 header t

/-- The effect relation of `Link::prepare`: one constructor per answer. -/
inductive PrepareRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    Option (fictionet_core.layer.Header fictionet_interface_frames.Device) →
      Link M A N O N6 R6 D6 Ow OU → Prop
  /-- The host itself asks. -/
  | asks {s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU}
      {header : fictionet_core.layer.Header fictionet_interface_frames.Device} :
      PrepareSettle mem s now s1 s2 s3 →
      deferredAt s3.deferred s3.now = false →
      PrepareAsk mem s3 (some header) s' →
      PrepareRun s now (some header) s'
  /-- It asks nothing, and an owed frame is ready: the head of the owed ring. -/
  | owed {s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU} {len : Usize} {slice : Slice Owed} {o : Owed} :
      PrepareSettle mem s now s1 s2 s3 →
      deferredAt s3.deferred s3.now = false →
      PrepareAsk mem s3 none s' →
      s'.owed_len ≠ 0#usize →
      mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s'.owed = ok slice →
      Slice.index_usize slice s'.owed_start = ok o →
      Link.owed_len_of mem o = ok len →
      PrepareRun s now (some { len, requested := (), least := 0#usize }) s'
  /-- It asks nothing and owes nothing. -/
  | rest {s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU} :
      PrepareSettle mem s now s1 s2 s3 →
      deferredAt s3.deferred s3.now = false →
      PrepareAsk mem s3 none s' →
      s'.owed_len = 0#usize →
      PrepareRun s now none s'
  /-- The layer below deferred a frame at the link's time: nothing. -/
  | held {s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU} :
      PrepareSettle mem s now s1 s2 s3 →
      deferredAt s3.deferred s3.now = true →
      PrepareHeld mem s3 s' →
      PrepareRun s now none s'

theorem timers_of_ite {s1 s2 : Link M A N O N6 R6 D6 Ow OU}
    (h : (if s1.now >= s1.due then discovery.Link.timers mem s1 s1.now else ok s1) = ok s2) :
    PrepareTimers mem s1 s2 := by
  by_cases hdue : s1.now >= s1.due
  · simp only [eq_true hdue, ↓reduceIte] at h
    exact .due hdue h
  · simp only [eq_false hdue, ↓reduceIte, ok.injEq] at h
    subst h
    exact .early hdue

private theorem ite_of_timers {s1 s2 : Link M A N O N6 R6 D6 Ow OU} (h : PrepareTimers mem s1 s2) :
    (if s1.now >= s1.due then discovery.Link.timers mem s1 s1.now else ok s1) = ok s2 := by
  cases h with
  | due hdue run => simp only [eq_true hdue, ↓reduceIte]; exact run
  | early hdue => simp only [eq_false hdue, ↓reduceIte]

theorem prune_of_ite {s2 s3 : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (h : (if s2.owed_len > 0#usize then discovery.Link.prune_owed mem s2 now else ok s2) = ok s3) :
    PreparePrune mem s2 now s3 := by
  by_cases howed : s2.owed_len > 0#usize
  · simp only [eq_true howed, ↓reduceIte] at h
    exact .owed howed h
  · simp only [eq_false howed, ↓reduceIte, ok.injEq] at h
    subst h
    exact .empty howed

private theorem ite_of_prune {s2 s3 : Link M A N O N6 R6 D6 Ow OU} {now : U64} (h : PreparePrune mem s2 now s3) :
    (if s2.owed_len > 0#usize then discovery.Link.prune_owed mem s2 now else ok s2) = ok s3 := by
  cases h with
  | owed howed run => simp only [eq_true howed, ↓reduceIte]; exact run
  | empty howed => simp only [eq_false howed, ↓reduceIte]

private theorem arp_of_ite {now : U64} {t s' : Link M A N O N6 R6 D6 Ow OU}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : (if now < t.arp_due then ok (none, t) else Link.request_header mem t) = ok (header, s')) :
    PrepareArp mem now t header s' := by
  by_cases harp : now < t.arp_due
  · simp only [eq_true harp, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .quiet harp
  · simp only [eq_false harp, ↓reduceIte] at h
    exact .request harp h

private theorem ite_of_arp {now : U64} {t s' : Link M A N O N6 R6 D6 Ow OU}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : PrepareArp mem now t header s') :
    (if now < t.arp_due then ok (none, t) else Link.request_header mem t) = ok (header, s') := by
  cases h with
  | quiet harp => simp only [eq_true harp, ↓reduceIte]
  | request harp run => simp only [eq_false harp, ↓reduceIte]; exact run

theorem PrepareArp.frame {now : U64} {s t : Link M A N O N6 R6 D6 Ow OU} {header} (tail : PrepareArp mem now s header t) :
    t = { s with neighbours := t.neighbours, owed_up := t.owed_up, owed_up_len := t.owed_up_len, arp_due := t.arp_due } := by
  cases tail with
  | quiet => rfl
  | request _ run => exact request_header_frame mem run

/-- What the host asks with changes only the places of the neighbours, what is owed upward and the two deadlines. -/
theorem PrepareAsk.frame {s t : Link M A N O N6 R6 D6 Ow OU} {header} (ask : PrepareAsk mem s header t) :
    t = { s with
      neighbours := t.neighbours, owed_up := t.owed_up, owed_up_len := t.owed_up_len, due := t.due, arp_due := t.arp_due } := by
  cases ask with
  | nd => rfl
  | due _ _ _ _ tail => rw [tail.frame]
  | idle _ tail => rw [tail.frame]

/-- What `prepare_ask` leaves while deferred keeps every field but the next
deadline. -/
theorem PrepareHeld.with_due {s3 s' : Link M A N O N6 R6 D6 Ow OU}
    (h : PrepareHeld mem s3 s') : s' = { s3 with due := s'.due } := by
  cases h <;> rfl

private theorem prepare_ask_effect {s t : Link M A N O N6 R6 D6 Ow OU} {header}
    (free : deferredAt s.deferred s.now = false) :
    Link.prepare_ask mem s = ok (header, t) ↔ PrepareAsk mem s header t := by
  unfold Link.prepare_ask
  simp only [deferred_now_eq, Std.bind_ok, free, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro run
    split at run
    · rename_i due
      obtain ⟨len, ready, run⟩ := Library.bind_ok_inv run
      split at run
      · rename_i some_
        cases Library.ok_inj run
        exact .nd due ready some_
      · rename_i none_
        obtain ⟨_, next, run⟩ := Library.bind_ok_inv run
        exact .due due ready none_ next (arp_of_ite mem run)
    · rename_i early
      exact .idle early (arp_of_ite mem run)
  · intro ask
    cases ask with
    | nd due ready some_ => rw [ite_eq_left due, ready, Std.bind_ok, ite_eq_left some_]
    | due due ready none_ next tail =>
      rw [ite_eq_left due, ready, Std.bind_ok, ite_eq_right none_, next, Std.bind_ok]
      exact ite_of_arp mem tail
    | idle early tail => rw [ite_eq_right early]; exact ite_of_arp mem tail

private theorem prepare_ask_held {s t : Link M A N O N6 R6 D6 Ow OU} {header}
    (held : deferredAt s.deferred s.now = true) :
    Link.prepare_ask mem s = ok (header, t) ↔ header = none ∧ PrepareHeld mem s t := by
  unfold Link.prepare_ask
  simp only [deferred_now_eq, Std.bind_ok, held, ↓reduceIte, ite_self]
  constructor
  · intro run
    split at run
    · rename_i due
      obtain ⟨len, ready, run⟩ := Library.bind_ok_inv run
      split at run
      · rename_i some_
        cases Library.ok_inj run
        exact ⟨rfl, .nd due ready some_⟩
      · rename_i none_
        obtain ⟨_, next, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact ⟨rfl, .due due ready none_ next⟩
    · rename_i early
      cases Library.ok_inj run
      exact ⟨rfl, .idle early⟩
  · rintro ⟨rfl, is⟩
    cases is with
    | nd due ready some_ => rw [ite_eq_left due, ready, Std.bind_ok, ite_eq_left some_]
    | due due ready none_ next => rw [ite_eq_left due, ready, Std.bind_ok, ite_eq_right none_, next, Std.bind_ok]
    | idle early => rw [ite_eq_right early]

/-- `prepare` after its prefix. -/
private theorem prepare_settled {s s1 s2 s3 : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (settle : PrepareSettle mem s now s1 s2 s3) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now = (do
      let (asks, t) ← Link.prepare_ask mem s3
      if asks.isSome then ok (asks, t) else
      if t.owed_len = 0#usize then ok (asks, t) else
      if deferredAt t.deferred t.now then ok (asks, t) else do
        let slice ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref t.owed
        let o ← Slice.index_usize slice t.owed_start
        let len ← Link.owed_len_of mem o
        ok (some { len, requested := (), least := 0#usize }, t)) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [settle.advance, Std.bind_ok, ite_of_timers mem settle.timers, Std.bind_ok,
    ite_of_prune mem settle.prune, Std.bind_ok]
  simp only [deferred_now_eq, Std.bind_ok, core.option.Option.is_some]

theorem prepare_to_run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (s' : Link M A N O N6 R6 D6 Ow OU)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now = ok (header, s')) :
    PrepareRun mem s now header s' := by
  have first := h
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at first
  obtain ⟨s1, advance, first⟩ := Library.bind_ok_inv first
  obtain ⟨s2, timers, first⟩ := Library.bind_ok_inv first
  obtain ⟨s3, prune, -⟩ := Library.bind_ok_inv first
  have settle : PrepareSettle mem s now s1 s2 s3 := ⟨advance, timers_of_ite mem timers, prune_of_ite mem prune⟩
  rw [prepare_settled mem settle] at h
  obtain ⟨⟨asks, t⟩, ask, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  cases held : deferredAt s3.deferred s3.now with
  | true =>
    obtain ⟨rfl, is⟩ := (prepare_ask_held mem held).mp ask
    have still : deferredAt t.deferred t.now = true := by rw [is.with_due]; exact held
    simp only [Option.isSome_none, Bool.false_eq_true, still, ↓reduceIte, ite_self] at h
    cases Library.ok_inj h
    exact .held settle held is
  | false =>
    replace ask := (prepare_ask_effect mem held).mp ask
    cases asks with
    | some => cases Library.ok_inj h; exact .asks settle held ask
    | none =>
      have still : deferredAt t.deferred t.now = false := by rw [ask.frame]; exact held
      simp only [Option.isSome_none, Bool.false_eq_true, still, ↓reduceIte] at h
      split at h
      · cases Library.ok_inj h; exact .rest settle held ask ‹_›
      · obtain ⟨_, read, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, at_, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, len, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h
        exact .owed settle held ask ‹_› read at_ len

theorem prepare_of_run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (s' : Link M A N O N6 R6 D6 Ow OU) (run : PrepareRun mem s now header s') :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now = ok (header, s') := by
  cases run with
  | asks settle free ask =>
    rw [prepare_settled mem settle, (prepare_ask_effect mem free).mpr ask, Std.bind_ok]; rfl
  | owed settle free ask some_ read at_ len =>
    have still : deferredAt s'.deferred s'.now = false := by rw [ask.frame]; exact free
    rw [prepare_settled mem settle, (prepare_ask_effect mem free).mpr ask]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Option.isSome_none, Bool.false_eq_true, still, some_, read, at_, len,
      ↓reduceIte]
  | rest settle free ask none_ =>
    rw [prepare_settled mem settle, (prepare_ask_effect mem free).mpr ask]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Option.isSome_none, Bool.false_eq_true, none_, ↓reduceIte]
  | held settle held is =>
    have still : deferredAt s'.deferred s'.now = true := by rw [is.with_due]; exact held
    rw [prepare_settled mem settle, (prepare_ask_held mem held).mpr ⟨rfl, is⟩]
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Option.isSome_none, Bool.false_eq_true, still, ↓reduceIte, ite_self]

/-- The effect lemma of `Link::prepare`, the only proof that unfolds it. -/
theorem prepare_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now = ok (header, s') ↔
      PrepareRun mem s now header s' :=
  ⟨prepare_to_run mem s now header s', prepare_of_run mem s now header s'⟩

/-- `prepare` reads `now` only through `Link::advance`: two calls whose clock
steps agree are the same call. -/
theorem prepare_advance_congr (s : Link M A N O N6 R6 D6 Ow OU) (now now' : U64)
    (h : Link.advance mem s now' = Link.advance mem s now) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now' =
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare mem s now := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [h]

/-! ## Reading a run branch by branch

A proof that follows `prepare` step by step states the prefix as a
`PrepareSettle` and the facts of the branch it is in, and reads the answer
with the lemma of that branch. -/

theorem PrepareTimers.unique {s1 a b : Link M A N O N6 R6 D6 Ow OU}
    (ha : PrepareTimers mem s1 a) (hb : PrepareTimers mem s1 b) : a = b :=
  Result.ok_injective ((ite_of_timers mem ha).symm.trans (ite_of_timers mem hb))

theorem PreparePrune.unique {s2 a b : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (ha : PreparePrune mem s2 now a) (hb : PreparePrune mem s2 now b) : a = b :=
  Result.ok_injective ((ite_of_prune mem ha).symm.trans (ite_of_prune mem hb))

theorem PrepareRun.settles {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {header}
    (run : PrepareRun mem s now header s') : ∃ s1 s2 s3, PrepareSettle mem s now s1 s2 s3 := by
  cases run <;> exact ⟨_, _, _, ‹_›⟩

/-- Two settles of the same call agree. -/
structure PrepareSettle.Same (s1 s2 s3 : Link M A N O N6 R6 D6 Ow OU)
    (s1' s2' s3' : Link M A N O N6 R6 D6 Ow OU) : Prop where
  clock : s1' = s1
  timers : s2' = s2
  prune : s3' = s3

theorem PrepareSettle.unique {s s1 s2 s3 s1' s2' s3' : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (h : PrepareSettle mem s now s1 s2 s3) (h' : PrepareSettle mem s now s1' s2' s3') :
    PrepareSettle.Same s1 s2 s3 s1' s2' s3' := by
  have clock : s1' = s1 := Result.ok_injective (h'.advance.symm.trans h.advance)
  subst clock
  have timers : s2' = s2 := h'.timers.unique mem h.timers
  subst timers
  have prune : s3' = s3 := h'.prune.unique mem h.prune
  subst prune
  exact { clock := rfl, timers := rfl, prune := rfl }

theorem zero_of_not_pos {n : Usize} (none_ : ¬ n > 0#usize) : n = 0#usize :=
  UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos none_)

variable {mem}

/-- Nothing is offered where the host asks nothing and owes nothing. -/
theorem PrepareRun.rest_of {s s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (run : PrepareRun mem s now none s') (settle : PrepareSettle mem s now s1 s2 s3)
    (free : deferredAt s3.deferred s3.now = false) : PrepareAsk mem s3 none s' ∧ s'.owed_len = 0#usize := by
  cases run with
  | rest settle' _ ask none_ =>
    obtain ⟨rfl, rfl, rfl⟩ := settle.unique mem settle'
    exact ⟨ask, none_⟩
  | held settle' held =>
    obtain ⟨rfl, rfl, rfl⟩ := settle.unique mem settle'
    rw [free] at held
    cases held

/-- `prepare` answers alike from two links that its prefix leaves alike. -/
theorem PrepareRun.from_settle {s t s1 s2 s3 t1 t2 s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {header}
    (run : PrepareRun mem s now header s') (settle : PrepareSettle mem s now s1 s2 s3)
    (settle' : PrepareSettle mem t now t1 t2 s3) : PrepareRun mem t now header s' := by
  cases run with
  | asks own free ask => obtain ⟨-, -, rfl⟩ := settle.unique mem own; exact .asks settle' free ask
  | owed own free ask owes slice item len =>
    obtain ⟨-, -, rfl⟩ := settle.unique mem own
    exact .owed settle' free ask owes slice item len
  | rest own free ask none_ => obtain ⟨-, -, rfl⟩ := settle.unique mem own; exact .rest settle' free ask none_
  | held own held is => obtain ⟨-, -, rfl⟩ := settle.unique mem own; exact .held settle' held is

/-- A run that offers nothing: after the prefix (`s3`) it may store the next deadline (`u`), and a look for an ARP request
finds none. -/
theorem PrepareRun.nothing {s t : Link M A N O N6 R6 D6 Ow OU} {now : U64} (run : PrepareRun mem s now none t) :
    ∃ s1 s2 s3 u, PrepareSettle mem s now s1 s2 s3 ∧
      (u = s3 ∨ ∃ due, discovery.Link.next_due mem s3 = ok due ∧ u = { s3 with due }) ∧
      (t = u ∨ ¬ s3.now < u.arp_due ∧ Link.request_header mem u = ok (none, t)) := by
  have looks {clock : U64} {u : Link M A N O N6 R6 D6 Ow OU} (tail : PrepareArp mem clock u none t) :
      t = u ∨ ¬ clock < u.arp_due ∧ Link.request_header mem u = ok (none, t) := by
    cases tail with
    | quiet => exact .inl rfl
    | request late run => exact .inr ⟨late, run⟩
  cases run with
  | rest settle _ ask _ =>
    cases ask with
    | due _ _ _ next tail => exact ⟨_, _, _, _, settle, .inr ⟨_, next, rfl⟩, looks tail⟩
    | idle _ tail => exact ⟨_, _, _, _, settle, .inl rfl, looks tail⟩
  | held settle _ is =>
    cases is with
    | nd | idle => exact ⟨_, _, _, _, settle, .inl rfl, .inl rfl⟩
    | due _ _ _ next => exact ⟨_, _, _, _, settle, .inr ⟨_, next, rfl⟩, .inl rfl⟩

/-- The ARP step when no request is due answers nothing and keeps the link. -/
theorem PrepareArp.quiet_of {now : U64} {t s' : Link M A N O N6 R6 D6 Ow OU}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (tail : PrepareArp mem now t header s') (harp : now < t.arp_due) :
    none = header ∧ t = s' := by
  cases tail with
  | quiet _ => exact ⟨rfl, rfl⟩
  | request hnot _ => exact absurd harp hnot

/-- Before the next ARP request is due, what the host asks with moves only the next deadline. -/
theorem PrepareAsk.quiet_arp {s t : Link M A N O N6 R6 D6 Ow OU} {header} (ask : PrepareAsk mem s header t)
    (early : s.now < s.arp_due) : t = { s with due := t.due } := by
  cases ask with
  | nd => rfl
  | due _ _ _ _ tail => obtain ⟨-, rfl⟩ := tail.quiet_of early; rfl
  | idle _ tail => obtain ⟨-, rfl⟩ := tail.quiet_of early; rfl

/-- The ARP step when a request is due answers `Link::request_header`. -/
theorem PrepareArp.request_of {now : U64} {t s' : Link M A N O N6 R6 D6 Ow OU}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (tail : PrepareArp mem now t header s') (harp : ¬ (now < t.arp_due)) :
    Link.request_header mem t = ok (header, s') := by
  cases tail with
  | quiet hlt => exact absurd hlt harp
  | request _ run => exact run

/-- The answer while the layer below deferred a frame at the link's time:
nothing, and the link the prefix left, with the next deadline stored when the
timers were due and ND had no frame. -/
theorem PrepareRun.held_of {s s1 s2 s3 s' : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (run : PrepareRun mem s now header s') (settle : PrepareSettle mem s now s1 s2 s3)
    (hdef : deferredAt s3.deferred s3.now = true) :
    none = header ∧ PrepareHeld mem s3 s' := by
  cases run with
  | held settle' _ tail =>
    obtain ⟨rfl, rfl, rfl⟩ := settle.unique mem settle'
    exact ⟨rfl, tail⟩
  | asks settle' free | owed settle' free | rest settle' free =>
    rw [(settle.unique mem settle').prune, hdef] at free
    cases free

/-- What `prepare` leaves while deferred: the prefix's link, or it with the
next deadline stored. -/
theorem PrepareHeld.eq_or_due {s3 s' : Link M A N O N6 R6 D6 Ow OU}
    (h : PrepareHeld mem s3 s') :
    s' = s3 ∨ ∃ (len : Usize) (due : U64), s3.now >= s3.due ∧
      discovery.Link.nd_ready_len mem s3 s3.now = ok len ∧ ¬ (len > 0#usize) ∧
      discovery.Link.next_due mem s3 = ok due ∧ s' = { s3 with due := due } := by
  cases h with
  | nd | idle => exact .inl rfl
  | due hdue hlen hpos hnext => exact .inr ⟨_, _, hdue, hlen, hpos, hnext, rfl⟩

/-- The timers step when the timers are due. -/
theorem PrepareTimers.run_of {s1 s2 : Link M A N O N6 R6 D6 Ow OU} (h : PrepareTimers mem s1 s2)
    (hdue : s1.now >= s1.due) : discovery.Link.timers mem s1 s1.now = ok s2 := by
  cases h with
  | due _ run => exact run
  | early hnot => exact absurd hdue hnot

/-- The timers step when the timers are not due keeps the link. -/
theorem PrepareTimers.eq_of {s1 s2 : Link M A N O N6 R6 D6 Ow OU} (h : PrepareTimers mem s1 s2)
    (hdue : ¬ (s1.now >= s1.due)) : s1 = s2 := by
  cases h with
  | due hyes _ => exact absurd hyes hdue
  | early _ => rfl

/-- The prune step when frames are owed. -/
theorem PreparePrune.run_of {s2 s3 : Link M A N O N6 R6 D6 Ow OU} {now : U64} (h : PreparePrune mem s2 now s3)
    (howed : s2.owed_len > 0#usize) : discovery.Link.prune_owed mem s2 now = ok s3 := by
  cases h with
  | owed _ run => exact run
  | empty hnot => exact absurd howed hnot

/-- The prune step when no frame is owed keeps the link. -/
theorem PreparePrune.eq_of {s2 s3 : Link M A N O N6 R6 D6 Ow OU} {now : U64} (h : PreparePrune mem s2 now s3)
    (howed : ¬ (s2.owed_len > 0#usize)) : s2 = s3 := by
  cases h with
  | owed hyes _ => exact absurd hyes howed
  | empty _ => rfl

end LinkEffect
