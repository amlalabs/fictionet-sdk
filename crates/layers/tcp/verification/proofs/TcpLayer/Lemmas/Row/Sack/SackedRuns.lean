import TcpProtoSpec.Endpoint.SackedSkip
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory

/-! # The runs the text counts against the scoreboard

The text keeps the runs in the order they were made, the scoreboard keeps them sorted. `RunsAre` says they are the same
runs. Two lists of runs that lie apart and hold the same octets are the same runs (`Separate.perm`), so one more block
in both leaves them the same (`RunsAre.add`). -/

open TcpProtoSpec
open TcpProtoSpec.SackRecovery (Apart Board)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopRowSackMerge (seqOff_ofNat lt32_seqOff_iff)

set_option autoImplicit false

namespace TcpLayerTopRowSack

/-- A run of the scoreboard, its ends as the wire carries them. -/
def wireRun (run : Nat × Nat) : SackBlock := ⟨UInt32.ofNat run.1, UInt32.ofNat run.2⟩

/-- `runs` are the runs of `board`, in some order. -/
def RunsAre (runs : List SackBlock) (board : Board) : Prop :=
  ∃ order : Board, order.Perm board ∧ runs = order.map wireRun

/-- A gap lies between two runs. -/
def Far (p q : Nat × Nat) : Prop := p.2 < q.1 ∨ q.2 < p.1

instance (p q : Nat × Nat) : Decidable (Far p q) := inferInstanceAs (Decidable (_ ∨ _))

instance : Std.Symm Far := ⟨fun _ _ => Or.symm⟩

/-- Runs that hold an octet each, with a gap between any two. -/
structure Separate (runs : Board) : Prop where
  holds : ∀ run ∈ runs, run.1 < run.2
  gaps : runs.Pairwise Far

theorem Separate.of_apart {board : Board} (apart : Apart board) : Separate board :=
  have ⟨holds, sorted⟩ := (TcpLayerScoreboard.apart_iff board).mp apart
  ⟨holds, sorted.imp .inl⟩

theorem Separate.of_perm {runs runs' : Board} (sep : Separate runs) (perm : runs.Perm runs') : Separate runs' :=
  ⟨fun run member => sep.holds run (perm.mem_iff.mpr member), (perm.pairwise_iff Or.symm).mp sep.gaps⟩

/-- Two runs with a common octet are one. -/
theorem Separate.same {runs : Board} (sep : Separate runs) {p q : Nat × Nat} (hp : p ∈ runs) (hq : q ∈ runs) {at_ : Nat}
    (inP : p.1 ≤ at_ ∧ at_ < p.2) (inQ : q.1 ≤ at_ ∧ at_ < q.2) : p = q := by
  by_contra other
  have : Far p q := sep.gaps.forall hp hq other
  unfold Far at this
  omega

/-- An interval of held octets lies in one run. -/
theorem Separate.one_run {runs : Board} (sep : Separate runs) {start stop : Nat} (lt : start < stop)
    (held : ∀ p, start ≤ p → p < stop → inBoard runs p) : ∃ run ∈ runs, run.1 ≤ start ∧ stop ≤ run.2 := by
  obtain ⟨run, member, low, high⟩ := held start (Nat.le_refl _) lt
  refine ⟨run, member, low, Nat.not_lt.mp fun short => ?_⟩
  obtain ⟨next, member', low', high'⟩ := held run.2 (by omega) short
  by_cases same : run = next
  · subst same
    omega
  · have : Far run next := sep.gaps.forall member member' same
    unfold Far at this
    omega

/-- Runs that lie apart are given by the octets they hold. -/
theorem Separate.perm {runs runs' : Board} (sep : Separate runs) (sep' : Separate runs')
    (octets : ∀ p, inBoard runs p ↔ inBoard runs' p) : runs.Perm runs' := by
  have nodup {l : Board} (sep : Separate l) : l.Nodup :=
    sep.gaps.imp_of_mem fun {p q} hp _ far same => by
      have := sep.holds p hp
      subst same
      unfold Far at far
      omega
  have sub {l l' : Board} (sep : Separate l) (sep' : Separate l') (octets : ∀ p, inBoard l p ↔ inBoard l' p) :
      ∀ run ∈ l, run ∈ l' := by
    intro run member
    have lt := sep.holds run member
    obtain ⟨outer, member', low, high⟩ := sep'.one_run lt fun p low high => (octets p).mp ⟨run, member, low, high⟩
    obtain ⟨back, member'', low', high'⟩ := sep.one_run (sep'.holds outer member') fun p low high =>
      (octets p).mpr ⟨outer, member', low, high⟩
    obtain rfl := sep.same member member'' ⟨Nat.le_refl _, lt⟩ ⟨by omega, by omega⟩
    rwa [show run = outer from Prod.ext (by omega) (by omega)]
  exact (List.perm_ext_iff_of_nodup (nodup sep) (nodup sep')).mpr fun run =>
    ⟨sub sep sep' octets run, sub sep' sep (fun p => (octets p).symm) run⟩

/-- The least run that holds both. -/
def joinRuns (p q : Nat × Nat) : Nat × Nat := (min p.1 q.1, max p.2 q.2)

/-- A block joined with runs that each overlap or touch it: it holds their octets and its own, and stays apart from
every run that lies apart from all of them. -/
theorem join_near {near : Board} {b : Nat × Nat} (lt : b.1 < b.2) (holds : ∀ q ∈ near, q.1 < q.2)
    (touch : ∀ q ∈ near, ¬ Far b q) :
    (near.foldl joinRuns b).1 < (near.foldl joinRuns b).2 ∧
    (∀ p, ((near.foldl joinRuns b).1 ≤ p ∧ p < (near.foldl joinRuns b).2) ↔ inBoard near p ∨ (b.1 ≤ p ∧ p < b.2)) ∧
    ∀ r : Nat × Nat, r.1 < r.2 → Far b r → (∀ q ∈ near, Far q r) → Far (near.foldl joinRuns b) r := by
  induction near generalizing b with
  | nil => exact ⟨lt, fun p => by simp [inBoard], fun _ _ far _ => far⟩
  | cons q near ih =>
    have hq := holds q List.mem_cons_self
    have tq := touch q List.mem_cons_self
    unfold Far at tq
    obtain ⟨lt', octets, apart⟩ := ih (b := joinRuns b q) (by simp only [joinRuns]; omega)
      (fun r member => holds r (.tail _ member))
      (fun r member => by
        have := touch r (.tail _ member)
        simp only [Far, joinRuns] at this ⊢
        omega)
    refine ⟨lt', fun p => ?_, fun r hr far fars => ?_⟩
    · rw [List.foldl_cons, octets p]
      simp only [inBoard, List.mem_cons, exists_eq_or_imp, joinRuns]
      constructor
      · rintro (h | h)
        · exact .inl (.inr h)
        · by_cases inQ : q.1 ≤ p ∧ p < q.2
          · exact .inl (.inl inQ)
          · exact .inr (by omega)
      · rintro ((h | h) | h)
        · exact .inr (by omega)
        · exact .inl h
        · exact .inr (by omega)
    · refine apart r hr ?_ fun s member => fars s (.tail _ member)
      have := fars q List.mem_cons_self
      simp only [Far, joinRuns] at far this ⊢
      omega

section
variable {U M : Nat} (span : M - U < 2147483648)
include span

/-- `lt32` between the wire forms of two positions of the window. -/
theorem lt32_window {a b : Nat} (ha : U ≤ a ∧ a ≤ M) (hb : U ≤ b ∧ b ≤ M) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = decide (a < b) := by
  have atA := seqOff_ofNat ha.1 (by omega)
  have atB := seqOff_ofNat hb.1 (by omega)
  rw [Bool.eq_iff_iff, lt32_seqOff_iff U _ _ (by omega) (by omega), atA, atB, decide_eq_true_iff]
  omega

/-- The run lies in the window. -/
private abbrev In (U M : Nat) (q : Nat × Nat) : Prop := U ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ M

omit span in
private theorem in_ends {q : Nat × Nat} (h : In U M q) : (U ≤ q.1 ∧ q.1 ≤ M) ∧ (U ≤ q.2 ∧ q.2 ≤ M) := by
  unfold In at h
  omega

theorem apart_wireRun {p q : Nat × Nat} (hp : In U M p) (hq : In U M q) :
    (wireRun p).apart (wireRun q) = decide (Far p q) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [SackBlock.apart, wireRun, lt32_window span (in_ends hp).2 (in_ends hq).1,
    lt32_window span (in_ends hq).2 (in_ends hp).1, Far, Bool.or_eq_true, decide_eq_true_eq]

theorem join_wireRun {near : Board} (inside : ∀ q ∈ near, In U M q) {b : Nat × Nat} (hb : In U M b) :
    (near.map wireRun).foldl SackBlock.join (wireRun b) = wireRun (near.foldl joinRuns b) := by
  induction near generalizing b with
  | nil => rfl
  | cons q near ih =>
    have hq := inside q List.mem_cons_self
    have one : (wireRun b).join (wireRun q) = wireRun (joinRuns b q) := by
      simp only [SackBlock.join, wireRun, lt32_window span (in_ends hq).1 (in_ends hb).1,
        lt32_window span (in_ends hb).2 (in_ends hq).2, decide_eq_true_eq, joinRuns, SackBlock.mk.injEq]
      constructor <;> split <;> congr 1 <;> omega
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, one]
    exact ih (fun r member => inside r (.tail _ member)) (by unfold In joinRuns at *; dsimp only; omega)

/-- **One more block.** The scoreboard takes the block `b` when it holds its octets afterwards in no more runs than it
has places, and refuses it when every place is taken and no run overlaps or touches `b`; the text does the same. -/
theorem RunsAre.add {places : Nat} {runs : List SackBlock} {board board' : Board} (are : RunsAre runs board)
    (apart : Apart board) (apart' : Apart board') (inside : ∀ q ∈ board, U ≤ q.1 ∧ q.2 ≤ M) {b : Nat × Nat}
    (hb : U ≤ b.1 ∧ b.1 < b.2 ∧ b.2 ≤ M)
    (step : ((∀ p, inBoard board' p ↔ inBoard board p ∨ (b.1 ≤ p ∧ p < b.2)) ∧ board'.length ≤ places) ∨
      (board' = board ∧ places ≤ board.length ∧ ∀ q ∈ board, Far b q)) :
    RunsAre (sackRunsAdd places runs (wireRun b)) board' := by
  obtain ⟨order, perm, rfl⟩ := are
  have sep := (Separate.of_apart apart).of_perm perm.symm
  have ins : ∀ q ∈ order, In U M q := fun q member =>
    have := inside q (perm.mem_iff.mp member)
    ⟨this.1, sep.holds q member, this.2⟩
  have near_eq : (order.map wireRun).filter (fun r => !(wireRun b).apart r) =
      (order.filter fun q => !decide (Far b q)).map wireRun := by
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun q member => by simp only [Function.comp, apart_wireRun span hb (ins q member)])
  have far_eq : (order.map wireRun).filter (wireRun b).apart = (order.filter fun q => decide (Far b q)).map wireRun := by
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun q member => by simp only [Function.comp, apart_wireRun span hb (ins q member)])
  have near_in : ∀ q ∈ order.filter (fun q => !decide (Far b q)), q ∈ order ∧ ¬ Far b q := fun q member => by
    simpa using List.mem_filter.mp member
  -- the runs of the text with the block taken
  have taken : Separate ((order.filter fun q => !decide (Far b q)).foldl joinRuns b ::
      order.filter fun q => decide (Far b q)) ∧
      ∀ p, inBoard ((order.filter fun q => !decide (Far b q)).foldl joinRuns b ::
        order.filter fun q => decide (Far b q)) p ↔ inBoard board p ∨ (b.1 ≤ p ∧ p < b.2) := by
    obtain ⟨lt, octets, apart⟩ := join_near hb.2.1 (fun q member => sep.holds q (near_in q member).1)
      (fun q member => (near_in q member).2)
    refine ⟨⟨fun q member => ?_, List.pairwise_cons.mpr ⟨fun r member => ?_, sep.gaps.filter _⟩⟩, fun p => ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact lt
      · exact sep.holds q (List.mem_filter.mp member).1
    · obtain ⟨member, far⟩ := List.mem_filter.mp member
      have far := of_decide_eq_true far
      exact apart r (sep.holds r member) far fun q near => sep.gaps.forall (near_in q near).1 member
        fun same => (near_in q near).2 (same ▸ far)
    · simp only [inBoard, List.mem_cons, exists_eq_or_imp, octets, ← perm.mem_iff, List.mem_filter, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not]
      constructor
      · rintro ((⟨q, ⟨member, -⟩, at_⟩ | at_) | ⟨q, ⟨member, -⟩, at_⟩)
        · exact .inl ⟨q, member, at_⟩
        · exact .inr at_
        · exact .inl ⟨q, member, at_⟩
      · rintro (⟨q, member, at_⟩ | at_)
        · by_cases far : Far b q
          · exact .inr ⟨q, ⟨member, far⟩, at_⟩
          · exact .inl (.inl ⟨q, ⟨member, far⟩, at_⟩)
        · exact .inl (.inr at_)
  unfold sackRunsAdd
  dsimp only
  rw [near_eq, far_eq, join_wireRun span (fun q member => ins q (near_in q member).1) hb, List.length_map,
    List.isEmpty_map, ← List.map_cons]
  rcases step with ⟨octets, room⟩ | ⟨rfl, full, far⟩
  · have same := taken.1.perm (Separate.of_apart apart') fun p => (taken.2 p).trans (octets p).symm
    rw [ite_eq_right]
    · exact ⟨_, same, rfl⟩
    · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, not_and, Nat.not_le]
      intro none
      have all : order.filter (fun q => decide (Far b q)) = order := List.filter_eq_self.mpr fun q member => by
        simpa using List.filter_eq_nil_iff.mp none q member
      have := same.length_eq
      rw [all, List.length_cons] at this
      omega
  · rw [ite_eq_left]
    · exact ⟨order, perm, rfl⟩
    · simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, perm.length_eq, full, and_true,
        List.filter_eq_nil_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      exact fun q member => far q (perm.mem_iff.mp member)

/-- Runs that all begin above `una` stay when SND.UNA moves there. -/
theorem RunsAre.kept {runs : List SackBlock} {board : Board} (are : RunsAre runs board) (apart : Apart board)
    (inside : ∀ q ∈ board, U ≤ q.1 ∧ q.2 ≤ M) {una : Nat} (at_ : U ≤ una ∧ una ≤ M) (above : ∀ q ∈ board, una < q.1) :
    (runs.filter fun run => lt32 (UInt32.ofNat una) run.left) = runs := by
  obtain ⟨order, perm, rfl⟩ := are
  refine List.filter_eq_self.mpr fun run counted => ?_
  obtain ⟨q, listed, rfl⟩ := List.mem_map.mp counted
  have member := perm.mem_iff.mp listed
  have ends := inside q member
  have lt := (Separate.of_apart apart).holds q member
  exact (lt32_window span at_ ⟨ends.1, by omega⟩).trans (decide_eq_true (above q member))

/-- SND.UNA moves to `una`: the scoreboard and the text keep the runs that begin above it. -/
theorem RunsAre.prune {runs : List SackBlock} {board board' : Board} (are : RunsAre runs board) (apart : Apart board)
    (apart' : Apart board') (inside : ∀ q ∈ board, U ≤ q.1 ∧ q.2 ≤ M) {una : Nat} (at_ : U ≤ una ∧ una ≤ M)
    (kept : ∀ q, q ∈ board' ↔ q ∈ board ∧ una < q.1) :
    RunsAre (runs.filter fun run => lt32 (UInt32.ofNat una) run.left) board' := by
  obtain ⟨order, perm, rfl⟩ := are
  have sep := Separate.of_apart apart
  refine ⟨order.filter fun q => decide (una < q.1), (perm.filter _).trans ?_, ?_⟩
  · refine Separate.perm ⟨fun q member => sep.holds q (List.mem_filter.mp member).1, sep.gaps.filter _⟩ (.of_apart apart')
      fun p => ?_
    simp only [inBoard, List.mem_filter, decide_eq_true_eq, kept]
  · rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun q member => ?_)
    have ends := inside q (perm.mem_iff.mp member)
    have lt := sep.holds q (perm.mem_iff.mp member)
    exact lt32_window span at_ ⟨ends.1, by omega⟩

end

end TcpLayerTopRowSack
