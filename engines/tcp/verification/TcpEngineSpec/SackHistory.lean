import TcpEngineSpec.WorkStep
import TcpEngineSpec.Stamps
import TcpEngineSpec.HeldBlocks
import TcpEngineSpec.Decorate
import TcpEngineSpec.Progress

/-!
# The SACK history holds nonempty blocks (decision 3)

RFC 2018 section 4: a receiver repeats the blocks it reported most
recently. The spec keeps them in `sackHistory`, recorded by `finishEffects`
from the SACK option of each ACK it sends, lifted back about RCV.NXT.
`reportBlocks` keeps a block of the history when a held block contains it
(`b.1 ≤ old.1 ∧ old.2 ≤ b.2`); the engine keeps the held run that contains
`old.1` when it reaches `old.2`. The two agree on every nonempty block, so
the refinement of `report_blocks` reads `Tcb.HistOk`: every block of the
history is nonempty.

It holds because the only SACK option a sent segment carries is the one
`decorate` adds, whose blocks are held blocks (`reportBlocks_held`). A held
block lies inside the receive window, which is less than half the sequence
space (`largestWindow`), so lifting its wire form back about RCV.NXT gives
the block itself (`lift_wire`), and held blocks are nonempty
(`heldBlocks_runs`).

The raw segments the events build carry no SACK option (`Effect.NoSack`);
this includes the deferred segments a batch releases (`Tcb.DeferredNoSack`).
The step-level statement over every event is in SackFrame.lean.
-/

namespace TcpSpec

set_option autoImplicit false

/-- RFC 2018 section 4: every block reported last time is a nonempty range. -/
def Tcb.HistOk (t : Tcb) : Prop := ∀ h ∈ t.sackHistory, h.1 < h.2

/-- A segment as an event builds it, before `decorate`: no SACK option. -/
def Segment.NoSack (p : Segment) : Prop := ∀ bs, TcpOption.sack bs ∉ p.options

/-- An effect with no SACK option in it. -/
def Effect.NoSack : Effect → Prop
  | .segment p => p.NoSack
  | _ => True

/-- The segments a batch holds back carry no SACK option. -/
def Tcb.DeferredNoSack (t : Tcb) : Prop := ∀ s ∈ t.deferredSegments, s.NoSack

/-- Every held position lies above RCV.NXT and less than the largest window
past it (`Tcb.HeldWf` with `honoredWindow t ≤ largestWindow`). -/
def Tcb.HeldNear (t : Tcb) : Prop :=
  ∀ e ∈ t.held, t.rcvNext < e.1 ∧ e.1 < t.rcvNext + largestWindow

theorem Tcb.WindowWf.heldNear {t : Tcb} (h : t.WindowWf) : t.HeldNear := by
  intro e he
  have b := h.2.2.2.2.1 e he
  have w := h.2.1
  constructor
  · exact b.1
  · have : (honoredWindow t : Int) ≤ largestWindow := by exact_mod_cast w
    omega

/-! ## `reportBlocks` lists held blocks -/

theorem reportBlocks_held (t : Tcb) (wd : Bool) : ∀ x ∈ reportBlocks t wd, x ∈ heldBlocks t := by
  intro x hx
  unfold reportBlocks at hx
  split at hx
  · simp at hx
  · dsimp only at hx
    have hm := List.mem_of_mem_take hx
    rw [List.mem_eraseDups] at hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨pos, -, hp⟩ := List.mem_flatMap.mp hm
        exact List.mem_of_find?_eq_some (Option.mem_toList.mp hp)
      · obtain ⟨old, -, hp⟩ := List.mem_filterMap.mp hm
        exact List.mem_of_find?_eq_some hp
    · exact hm

/-- A held block, near RCV.NXT, survives its wire form: lifting both ends
back about RCV.NXT gives the block, and it is nonempty. -/
theorem held_block_lift (t : Tcb) (near : t.HeldNear) (x : Int × Int) (hx : x ∈ heldBlocks t) :
    liftSeq t.rcvNext (wireSeq x.1) < liftSeq t.rcvNext (wireSeq x.2) := by
  obtain ⟨nonempty, -, covers⟩ := heldBlocks_runs t
  have lt := nonempty x hx
  obtain ⟨e1, he1, h1⟩ := (covers x.1).mpr ⟨x, hx, le_rfl, lt⟩
  obtain ⟨e2, he2, h2⟩ := (covers (x.2 - 1)).mpr ⟨x, hx, by omega, by omega⟩
  have n1 := near e1 he1
  have n2 := near e2 he2
  have big : (largestWindow : Int) = 1073725440 := by rw [largestWindow_value]; rfl
  rw [Stamps.lift_wire t.rcvNext x.1 (by omega) (by omega),
    Stamps.lift_wire t.rcvNext x.2 (by omega) (by omega)]
  exact lt

/-! ## `decorate` adds the one SACK option -/

theorem decorateAck_noSack (t : Tcb) (p : Segment) (np : p.NoSack) : (decorateAck t p).NoSack := by
  intro bs hm
  have hh : (decorateHeader t p).options = p.options := by
    unfold decorateHeader
    split <;> rfl
  unfold decorateAck decorateStamp at hm
  dsimp only at hm
  rw [hh] at hm
  split at hm
  · exact np bs hm
  · split at hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact np bs (List.mem_filter.mp hm).1
      · simp at hm
    · exact np bs hm

/-- Every SACK option of a decorated segment whose raw form had none lists
`reportBlocks` blocks of the TCB it was decorated from. -/
theorem decorate_sack (before t : Tcb) (p : Segment) (np : p.NoSack) (bs : List SackBlock)
    (h : TcpOption.sack bs ∈ (decorate before t p).options) :
    ∃ wd, bs = (reportBlocks t wd).map (fun b => ⟨wireSeq b.1, wireSeq b.2⟩) := by
  rw [decorate_split] at h
  have na := decorateAck_noSack t p np
  have hf : ∀ q : Segment, (decorateFlags before t q).options = q.options := fun _ => rfl
  rw [hf] at h
  unfold decorateSack at h
  dsimp only at h
  split at h
  · rcases List.mem_append.mp h with hm | hm
    · exact absurd hm (na bs)
    · simp at hm
  · split at h
    · rcases List.mem_append.mp h with hm | hm
      · exact absurd hm (na bs)
      · simp only [List.mem_singleton, TcpOption.sack.injEq] at hm
        exact ⟨_, hm⟩
    · exact absurd h (na bs)

/-! ## `finishEffects` records only nonempty blocks -/

/-- The blocks of one option as `finishEffects` records them. -/
def sackLift (base : Int) : TcpOption → List (Int × Int)
  | .sack blocks => blocks.map (fun b => (liftSeq base b.left, liftSeq base b.right))
  | _ => []

/-- One segment of the fold: the history is kept, or it is the blocks of
the segment decorated from a TCB with the same held text. -/
theorem finishFold_sackHistory (before : Tcb) (acc : Tcb × List Effect) (raw : Segment) :
    ∃ w : Tcb, w.held = acc.1.held ∧
      ((Work.finishFold before acc (.segment raw)).1.sackHistory = acc.1.sackHistory ∨
        (Work.finishFold before acc (.segment raw)).1.sackHistory =
          (decorate before w raw).options.flatMap (sackLift acc.1.rcvNext)) := by
  refine ⟨if raw.rst && !holdsSequence acc.1.state then
      { acc.1 with timestampsActive := before.timestampsActive, tsRecent := before.tsRecent }
    else acc.1, by split <;> rfl, ?_⟩
  simp only [Work.finishFold]
  split <;> split
  all_goals first
    | (right; rfl)
    | (left; rfl)

/-- One step of the fold keeps the history nonempty, the held text and
RCV.NXT. -/
theorem finishFold_hist (before t : Tcb) (near : t.HeldNear) (acc : Tcb × List Effect)
    (e : Effect) (ne : e.NoSack) (held : acc.1.held = t.held) (next : acc.1.rcvNext = t.rcvNext)
    (h : acc.1.HistOk) :
    (Work.finishFold before acc e).1.HistOk ∧ (Work.finishFold before acc e).1.held = t.held ∧
      (Work.finishFold before acc e).1.rcvNext = t.rcvNext := by
  cases e with
  | segment raw =>
    refine ⟨?_, held, next⟩
    obtain ⟨w, hw, hs⟩ := finishFold_sackHistory before acc raw
    intro x hm
    rcases hs with hs | hs
    · rw [hs] at hm
      exact h x hm
    · rw [hs] at hm
      obtain ⟨o, ho, hx⟩ := List.mem_flatMap.mp hm
      cases o with
      | sack bs =>
        obtain ⟨wd, rfl⟩ := decorate_sack _ _ raw ne bs ho
        simp only [sackLift, List.map_map] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have yh : y ∈ heldBlocks t := by
          have := reportBlocks_held w wd y hy
          unfold heldBlocks at this ⊢
          rwa [hw, held] at this
        rw [next]
        exact held_block_lift t near y yh
      | _ => simp [sackLift] at hx
  | _ => exact ⟨h, held, next⟩

theorem foldl_inv {α β : Type} (f : α → β → α) (P : α → Prop) (Q : β → Prop)
    (step : ∀ a b, P a → Q b → P (f a b)) :
    ∀ (l : List β) (a : α), P a → (∀ b ∈ l, Q b) → P (l.foldl f a) := by
  intro l
  induction l with
  | nil => intro a h _; exact h
  | cons b rest ih =>
    intro a h q
    exact ih (f a b) (step a b h (q b (List.mem_cons_self ..)))
      (fun x hx => q x (List.mem_cons_of_mem _ hx))

/-- `finishEffects` records only nonempty blocks, from raw segments with no
SACK option and a TCB whose held text is near RCV.NXT. -/
theorem finishEffects_hist (before t : Tcb) (es : List Effect) (plain : ∀ e ∈ es, e.NoSack)
    (near : t.HeldNear) (h : t.HistOk) : (finishEffects before t es).1.HistOk := by
  rw [Work.finishEffects_fold]
  have sub : ∀ e ∈ Work.piggyback es, e.NoSack := by
    intro e he
    unfold Work.piggyback at he
    split at he
    · exact plain e (List.mem_filter.mp he).1
    · exact plain e he
  exact (foldl_inv (Work.finishFold before)
    (fun acc => acc.1.HistOk ∧ acc.1.held = t.held ∧ acc.1.rcvNext = t.rcvNext) Effect.NoSack
    (fun acc e hp hq => finishFold_hist before t near acc e hq hp.2.1 hp.2.2 hp.1)
    _ (t, []) ⟨h, rfl, rfl⟩ sub).1

/-! ## `finalize` -/

/-- `finalize` records through `finishEffects` and adds no segment of its
own; its timers leave the history and the deferred segments alone. -/
theorem finalize_hist (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (plain : ∀ e ∈ effects, e.NoSack) (near : after.HeldNear)
    (h : after.HistOk) :
    (finalize before c refresh after effects).1.HistOk ∧
      (finalize before c refresh after effects).1.deferredSegments = after.deferredSegments := by
  unfold finalize
  dsimp only
  refine ⟨finishEffects_hist before _ _ ?_ near h, (finishEffects_deferred before _ _).1⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · exact plain e he
    · split at he
      · rw [List.mem_singleton.mp he]
        trivial
      · cases he
  · split at he
    · rw [List.mem_singleton.mp he]
      trivial
    · cases he

#print axioms reportBlocks_held
#print axioms held_block_lift
#print axioms decorate_sack
#print axioms finishEffects_hist
#print axioms finalize_hist

end TcpSpec
