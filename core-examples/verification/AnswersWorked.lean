module
public import Answers
public import ExampleSpec
@[expose] public section

/-! The law of `Answers.lean`, worked: IP's `Send` and `Refused`, the TCP
host's command and answer, a machine with a timer, and the exchange the law
rules out. Spec level only: nothing here reads a translation. -/

open Aeneas.Std

namespace Machines

/-! ## The two cases worked

A `Desk` is a machine of two queues. Each input queues items upward and
downward as two functions say. `post` has IP's shape: a packet from below
goes up unasked, and a `Send` from above goes down as a frame when it fits
and comes back up as a refusal when it does not. `host` has the TCP host's
shape: every command from above is answered, and goes down; a delivery from
below goes up and is released with a call down; a refusal from below goes
up as an answer and causes no call.

Neither is calm (`desk_not_calm`). Both meet `Answers`, so `post` under
`host` has a joint rank, the pair answers, and the pair under another
`host` has a joint rank again. -/

namespace Answers.Worked

def nat : Rank Nat := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩

/-- Two queues and the ghost trace. -/
structure Desk (B U W D : Type) where
  up : List U
  down : List D
  trace : Trace B U W D

variable {B U W D X : Type}

/-- Queue what `h` says for each input. -/
def Desk.feed (h : X → List U × List D) (a : Desk B U W D) (xs : List X) : Desk B U W D :=
  { a with up := a.up ++ xs.flatMap (fun x => (h x).1)
           down := a.down ++ xs.flatMap (fun x => (h x).2) }

/-- A pull upward gives the oldest item queued upward. -/
def upOut : Outlet (Desk B U W D) U where
  K := Nat
  rank := nat
  measure a := a.up.length
  give a o a' := o = a.up.head? ∧
    a' = { a with up := a.up.drop 1, trace := { a.trace with up := a.trace.up ++ o.toList } }
  holds a := a.up ≠ []
  some_lt := by
    rintro ⟨up, down, tr⟩ _ x ⟨h, rfl⟩
    cases up with
    | nil => simp at h
    | cons y ys =>
      show ys.length < ys.length + 1
      omega
  some_holds := by
    rintro ⟨up, down, tr⟩ _ x ⟨h, -⟩
    cases up with
    | nil => simp at h
    | cons y ys => simp
  none_same := by
    rintro ⟨up, down, tr⟩ _ ⟨h, rfl⟩
    cases up with
    | nil => simp
    | cons y ys => simp at h

/-- A pull downward gives the oldest item queued downward. -/
def downOut : Outlet (Desk B U W D) D where
  K := Nat
  rank := nat
  measure a := a.down.length
  give a o a' := o = a.down.head? ∧
    a' = { a with down := a.down.drop 1
                  trace := { a.trace with down := a.trace.down ++ o.toList } }
  holds a := a.down ≠ []
  some_lt := by
    rintro ⟨up, down, tr⟩ _ x ⟨h, rfl⟩
    cases down with
    | nil => simp at h
    | cons y ys =>
      show ys.length < ys.length + 1
      omega
  some_holds := by
    rintro ⟨up, down, tr⟩ _ x ⟨h, -⟩
    cases down with
    | nil => simp at h
    | cons y ys => simp
  none_same := by
    rintro ⟨up, down, tr⟩ _ ⟨h, rfl⟩
    cases down with
    | nil => simp
    | cons y ys => simp at h

/-- The machine of two queues. It always has room and has no timer. A step
says it did something when it took an input. -/
def desk (below : B → List U × List D) (above : W → List U × List D) :
    Spec (Desk B U W D) B U W D where
  init a := a = ⟨[], [], ⟨[], [], [], []⟩⟩
  Inv _ := True
  takeBelow a _ xs did a' := did = !xs.isEmpty ∧
    a' = { a.feed below xs with trace := { a.trace with below := a.trace.below ++ xs } }
  takeAbove a _ ws did a' := did = !ws.isEmpty ∧
    a' = { a.feed above ws with trace := { a.trace with above := a.trace.above ++ ws } }
  roomBelow _ _ := True
  roomAbove _ _ := True
  wake _ := none
  spent _ := False
  up := upOut
  down := downOut
  trace a := a.trace
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp _ := True
  GuaranteesDown _ := True

/-- Inputs that queue no item of a kind upward leave its count as it was. -/
theorem count_feed (p : U → Bool) (h : X → List U × List D) (xs : List X)
    (none : ∀ x ∈ xs, ∀ u ∈ (h x).1, p u = false) :
    (xs.flatMap (fun x => (h x).1)).countP p = 0 := by
  rw [List.countP_eq_zero]
  intro u hu
  obtain ⟨x, hx, hux⟩ := List.mem_flatMap.mp hu
  simp [none x hx u hux]

/-- Inputs that queue nothing downward queue nothing downward. -/
theorem down_feed (h : X → List U × List D) (xs : List X) (none : ∀ x ∈ xs, (h x).2 = []) :
    xs.flatMap (fun x => (h x).2) = [] :=
  List.flatMap_eq_nil_iff.mpr none

/-- The rank of a machine of two queues. `news` counts the news queued
upward, `answers` the other items queued upward, and `calls` the items
queued downward. -/
def deskTiers (isNews : U → Bool) : Tiers (Desk B U W D) where
  Knews := Nat
  Kcalls := Nat
  Kanswers := Nat
  Krest := Unit
  rnews := nat
  rcalls := nat
  ranswers := nat
  rrest := Rank.unit
  news a := a.up.countP isNews
  calls a := a.down.length
  answers a := a.up.countP (fun u => !isNews u)
  rest _ := ()

/-- A machine of two queues answers when a command from above queues no
news upward, and a reply from below queues no news upward and nothing
downward. -/
def deskAnswers (below : B → List U × List D) (above : W → List U × List D)
    (isNews : U → Bool) (reply : B → Prop)
    (asked : ∀ w, ∀ u ∈ (above w).1, isNews u = false)
    (quiet : ∀ b, reply b → (∀ u ∈ (below b).1, isNews u = false) ∧ (below b).2 = []) :
    Answers (desk below above) (deskTiers isNews) where
  unasked u := isNews u = true
  reply := reply
  takeBelow := by
    rintro a now did a' ⟨rfl, rfl⟩
    exact ⟨Or.inr (by simp [Desk.feed]), fun h => by simp at h⟩
  takeAbove := by
    rintro a now did a' ⟨rfl, rfl⟩
    exact ⟨Or.inr (by simp [Desk.feed]), fun h => by simp at h⟩
  above_news := by
    rintro a now ws did a' ⟨-, rfl⟩
    refine Or.inr ?_
    show (a.up ++ ws.flatMap (fun x => (above x).1)).countP isNews = a.up.countP isNews
    rw [List.countP_append, count_feed isNews above ws (fun w _ => asked w)]
    rfl
  below_reply := by
    rintro a now xs did a' ⟨-, rfl⟩ - replies
    refine Or.inr ?_
    show ((a.up ++ xs.flatMap (fun x => (below x).1)).countP isNews,
        (a.down ++ xs.flatMap (fun x => (below x).2)).length) =
      (a.up.countP isNews, a.down.length)
    rw [List.countP_append,
      count_feed isNews below xs (fun x hx => (quiet x (replies x hx)).1),
      down_feed below xs (fun x hx => (quiet x (replies x hx)).2)]
    simp
  giveUp := by
    rintro ⟨up, down, tr⟩ x _ ⟨h, rfl⟩
    cases up with
    | nil => simp at h
    | cons y ys =>
      by_cases n : isNews y = true
      · refine Or.inl ?_
        show ys.countP isNews < (y :: ys).countP isNews
        simp [n]
      · refine Or.inr ⟨?_, Or.inr rfl, ?_⟩
        · show ys.countP isNews = (y :: ys).countP isNews
          simp [n]
        · show ys.countP (fun u => !isNews u) < (y :: ys).countP (fun u => !isNews u)
          simp [n]
  giveUp_unasked := by
    rintro ⟨up, down, tr⟩ x _ ⟨h, rfl⟩ u
    cases up with
    | nil => simp at h
    | cons y ys =>
      have e : x = y := by simpa using h
      subst e
      show ys.countP isNews < (x :: ys).countP isNews
      have n : isNews x = true := u
      simp [n]
  giveDown := by
    rintro ⟨up, down, tr⟩ y _ ⟨h, rfl⟩
    cases down with
    | nil => simp at h
    | cons z zs =>
      refine Or.inr ⟨rfl, Or.inr rfl, ?_⟩
      show zs.length < zs.length + 1
      omega

/-- A machine of two queues that answers some command is not calm: the
command can be taken and its answer pulled forever. -/
theorem desk_not_calm (below : B → List U × List D) (above : W → List U × List D) (w : W)
    (answers : (above w).1 ≠ []) (c : Calm (desk below above)) : False := by
  have step : ∀ a : Desk B U W D, ∃ a', c.rup.lt (c.up a') (c.up a) := by
    intro a
    let a₁ : Desk B U W D :=
      { a.feed above [w] with trace := { a.trace with above := a.trace.above ++ [w] } }
    have took : (desk below above).takeAbove a 0#u64 [w] true a₁ := ⟨rfl, rfl⟩
    cases q : a₁.up with
    | nil =>
      have : a.up ++ ((above w).1 ++ []) = [] := by simpa [a₁, Desk.feed] using q
      simp [answers] at this
    | cons u us =>
      let a₂ : Desk B U W D :=
        { a₁ with up := a₁.up.drop 1, trace := { a₁.trace with up := a₁.trace.up ++ [u] } }
      have gave : (desk below above).up.give a₁ (some u) a₂ := ⟨by rw [q]; rfl, rfl⟩
      exact ⟨a₂, Rank.lt_of_lt_of_le (c.giveUp_up gave) (c.above_up took)⟩
  have ends : ∀ k, ∀ a : Desk B U W D, c.up a = k → False := fun k =>
    c.rup.wf.induction (C := fun k => ∀ a : Desk B U W D, c.up a = k → False) k (fun k ih a e => by
      obtain ⟨a', h⟩ := step a
      exact ih (c.up a') (e ▸ h) a' rfl)
  exact ends _ ⟨[], [], ⟨[], [], [], []⟩⟩ rfl

/-! ### IP's `Send` and `Refused`, the TCP host's command and answer -/

/-- What crosses upward: news the lower machine gives unasked, or its answer
to a call. -/
inductive Up where
  | news (x : Nat)
  | answer (x : Nat)

def Up.isNews : Up → Bool
  | .news _ => true
  | .answer _ => false

/-- IP's shape. A packet from below goes up unasked. A send from above goes
down as a frame when it is no larger than `limit`, and is refused upward
when it is larger. -/
def post (limit : Nat) : Spec (Desk Nat Up Nat Nat) Nat Up Nat Nat :=
  desk (fun x => ([Up.news x], []))
    (fun x => if x ≤ limit then ([], [x]) else ([Up.answer x], []))

/-- The TCP host's shape. Every command from above is answered and goes
down. A delivery from below goes up unasked and is released with a call
down. A refusal from below goes up as an answer and causes no call. -/
def host : Spec (Desk Up Up Nat Nat) Up Up Nat Nat :=
  desk (fun b => match b with
      | .news x => ([Up.news x], [x])
      | .answer x => ([Up.answer x], []))
    (fun x => ([Up.answer x], [x]))

/-- `post` refuses a send larger than its limit, so it is not calm. -/
theorem post_not_calm (limit : Nat) (c : Calm (post limit)) : False :=
  desk_not_calm _ _ (limit + 1) (by simp) c

/-- `host` answers every command, so it is not calm. -/
theorem host_not_calm (c : Calm host) : False :=
  desk_not_calm _ _ 0 (by simp) c

/-- `post` answers: a refusal is not news. It takes no replies. -/
def postAnswers (limit : Nat) : Answers (post limit) (deskTiers Up.isNews) :=
  deskAnswers _ _ Up.isNews (fun _ => False)
    (by
      intro w u hu
      split at hu
      · simp at hu
      · simp only [List.mem_singleton] at hu
        subst hu
        rfl)
    (fun _ h => h.elim)

/-- `host` answers: its answer to a command is not news, and a refusal from
below is a reply that causes no call. -/
def hostAnswers : Answers host (deskTiers Up.isNews) :=
  deskAnswers _ _ Up.isNews (fun b => b.isNews = false)
    (by
      intro w u hu
      simp only [List.mem_singleton] at hu
      subst hu
      rfl)
    (by
      rintro (x | x) h
      · cases h
      · refine ⟨?_, rfl⟩
        intro u hu
        simp only [List.mem_singleton] at hu
        subst hu
        rfl)

/-- What a lower machine of these does not give unasked is a reply for a
`host`. -/
theorem fits {A B W D : Type} {Sp : Spec A B Up W D} {t : Tiers A} (c : Answers Sp t)
    (same : ∀ u, c.unasked u ↔ u.isNews = true) : Fits id c hostAnswers := by
  intro x h
  show x.isNews = false
  cases e : x.isNews with
  | false => rfl
  | true => exact absurd ((same x).mpr e) h

/-- `post` under `host` has a joint rank. -/
def twoJoint (limit : Nat) : Joint (post limit) host id id :=
  joint id (fits (postAnswers limit) (fun _ => Iff.rfl))

/-- The pair answers, with the pair's rank. -/
noncomputable def twoAnswers (limit : Nat) :
    Answers (Spec.stack (twoJoint limit)) ((deskTiers Up.isNews).pair (deskTiers Up.isNews)) :=
  stack id (fits (postAnswers limit) (fun _ => Iff.rfl))

/-- The pair under another `host` has a joint rank. -/
noncomputable def threeJoint (limit : Nat) : Joint (Spec.stack (twoJoint limit)) host id id :=
  joint id (fits (twoAnswers limit) (fun _ => Iff.rfl))

/-- The tower of three answers. -/
noncomputable def threeAnswers (limit : Nat) :
    Answers (Spec.stack (threeJoint limit))
      (((deskTiers Up.isNews).pair (deskTiers Up.isNews)).pair (deskTiers Up.isNews)) :=
  stack id (fits (twoAnswers limit) (fun _ => Iff.rfl))

/-! The tower's spec keeps `Laws` and `Progress`, with the joints the law
gave. -/

theorem desk_laws (below : B → List U × List D) (above : W → List U × List D) :
    (desk below above).Laws where
  init_trace h := by subst h; rfl
  takeBelow := by rintro a now xs did a' ⟨-, rfl⟩; rfl
  takeAbove := by rintro a now ws did a' ⟨-, rfl⟩; rfl
  giveUp := by rintro a o a' ⟨rfl, rfl⟩; rfl
  giveDown := by rintro a o a' ⟨rfl, rfl⟩; rfl
  inv_init _ := trivial
  inv_takeBelow _ _ := trivial
  inv_takeAbove _ _ := trivial
  inv_giveUp _ _ := trivial
  inv_giveDown _ _ := trivial
  guarantees _ := ⟨trivial, trivial⟩

/-- A step of a `Desk` on no input changes nothing. -/
theorem Desk.feed_nil (h : X → List U × List D) (a : Desk B U W D) : a.feed h [] = a := by
  cases a
  simp [Desk.feed]

theorem desk_progress (below : B → List U × List D) (above : W → List U × List D) :
    (desk below above).Progress where
  quietBelow := by
    rintro a now xs a' ⟨e, rfl⟩
    have nil : xs = [] := by cases xs <;> simp at e ⊢
    subst nil
    refine ⟨rfl, ?_⟩
    have same : ({ a.feed below [] with
        trace := { a.trace with below := a.trace.below ++ [] } } : Desk B U W D) = a := by
      rw [Desk.feed_nil]
      cases a
      simp
    rw [same]
    exact Spec.Same.refl _ _
  quietAbove := by
    rintro a now ws a' ⟨e, rfl⟩
    have nil : ws = [] := by cases ws <;> simp at e ⊢
    subst nil
    refine ⟨rfl, ?_⟩
    have same : ({ a.feed above [] with
        trace := { a.trace with above := a.trace.above ++ [] } } : Desk B U W D) = a := by
      rw [Desk.feed_nil]
      cases a
      simp
    rw [same]
    exact Spec.Same.refl _ _
  worksBelow := by
    intro a now xs did a' _ due _
    exact False.elim due
  worksAbove := by
    intro a now ws did a' _ due _
    exact False.elim due
  idleBelow := by
    rintro a now a' _ ⟨e, -⟩
    simp at e
  idleAbove := by
    rintro a now a' _ ⟨e, -⟩
    simp at e
  blocked := by
    intro a _ full
    rcases full with ⟨_, full⟩ | ⟨_, full⟩ <;> exact absurd trivial full
  live _ h := h

/-- A `host` on top always has room below, so the pair never waits on
itself. -/
theorem host_free {A B X Y D : Type} (Sp : Spec A B X Y D) (f : X → Up) (g : Nat → Y) :
    Sp.Free host f g := by
  intro a _ hb full _ _
  obtain ⟨_, _, -, r⟩ := Outlet.not_fits (O := Sp.up.map f) hb full
  exact absurd trivial r

theorem two_laws (limit : Nat) : (Spec.stack (twoJoint limit)).Laws :=
  Spec.stack_laws (desk_laws _ _) (desk_laws _ _) (fun _ _ => trivial) (fun _ _ => trivial) _

theorem two_progress (limit : Nat) : (Spec.stack (twoJoint limit)).Progress :=
  Spec.stack_progress (desk_progress _ _) (desk_progress _ _) _ (host_free _ id id)

theorem three_laws (limit : Nat) : (Spec.stack (threeJoint limit)).Laws :=
  Spec.stack_laws (two_laws limit) (desk_laws _ _) (fun _ _ => trivial) (fun _ _ => trivial) _

theorem three_progress (limit : Nat) : (Spec.stack (threeJoint limit)).Progress :=
  Spec.stack_progress (two_progress limit) (desk_progress _ _) _ (host_free _ id id)

/-- Both machines fresh. -/
def fresh : Desk Nat Up Nat Nat × Desk Up Up Nat Nat :=
  (⟨[], [], ⟨[], [], [], []⟩⟩, ⟨[], [], ⟨[], [], [], []⟩⟩)

/-- A refused send, as one step of the pair. The limit is 100 and the
command is a send of 200. `host` answers the command and calls `post`.
`post` refuses, the refusal crosses up, `host` passes it up as an answer and
calls nothing more, and the step ends at rest: `post` has sent no frame and
the pair holds the two answers for its upper neighbor. -/
theorem refused_returns :
    ∃ a', (Spec.stack (twoJoint 100)).takeAbove fresh 0#u64 [200] true a' ∧
      a'.1.down = [] ∧ a'.1.up = [] ∧ a'.2.down = [] ∧
      a'.2.up = [Up.answer 200, Up.answer 200] := by
  let h₁ : Desk Up Up Nat Nat := ⟨[.answer 200], [200], ⟨[], [], [200], []⟩⟩
  let h₂ : Desk Up Up Nat Nat := ⟨[.answer 200], [], ⟨[], [], [200], [200]⟩⟩
  let h₃ : Desk Up Up Nat Nat :=
    ⟨[.answer 200, .answer 200], [], ⟨[.answer 200], [], [200], [200]⟩⟩
  let p₁ : Desk Nat Up Nat Nat := ⟨[.answer 200], [], ⟨[], [], [200], []⟩⟩
  let p₂ : Desk Nat Up Nat Nat := ⟨[], [], ⟨[], [.answer 200], [200], []⟩⟩
  refine ⟨(p₂, h₃), ⟨h₁, true, true, ⟨rfl, rfl⟩, ?_, rfl⟩, rfl, rfl, rfl, rfl⟩
  refine Talk.Passes.across (ts := [200]) (f := h₂) (g := p₁) (e := true)
    (Or.inr ⟨by simp [Spec.talkDown, Outlet.map, host, desk, downOut, h₁], fun _ _ _ => trivial⟩)
    (Gives.some ⟨some 200, ⟨rfl, rfl⟩, rfl⟩ (Gives.nil _)) ⟨rfl, rfl⟩ ?_
  refine Talk.Passes.back (rs := [.answer 200]) (f := h₃) (g := p₂) (e := false)
    (Or.inr ⟨by simp [Spec.talkDown, Outlet.map, post, desk, upOut, p₁], fun _ _ _ => trivial⟩)
    (Gives.some ⟨some (.answer 200), ⟨rfl, rfl⟩, rfl⟩ (Gives.nil _)) ⟨rfl, rfl⟩ ?_
  refine Talk.Passes.rest ?_ ?_
  · rintro (due | ⟨holds, -⟩)
    · exact due
    · exact holds rfl
  · rintro (due | ⟨holds, -⟩)
    · exact due
    · exact holds rfl

/-! ### Why the boundary must fit

`echo` sends every call from above back up. `caller` calls down on every
item it takes from below. One item between them crosses forever, so the
pair has no joint rank at all. Under the law the pair is ruled out at the
boundary: what `echo` gives up is caused from above, so it is not unasked,
and `caller` does not take it as a reply. -/

/-- Sends every call from above back up. -/
def echo : Spec (Desk Nat Nat Nat Nat) Nat Nat Nat Nat :=
  desk (fun _ => ([], [])) (fun w => ([w], []))

/-- Calls down on every item from below. -/
def caller : Spec (Desk Nat Nat Nat Nat) Nat Nat Nat Nat :=
  desk (fun x => ([], [x])) (fun _ => ([], []))

/-- `echo` under `caller` has no joint rank. -/
theorem echo_caller_no_joint (J : Joint echo caller id id) : False := by
  have round : ∀ s : Desk Nat Nat Nat Nat × Desk Nat Nat Nat Nat, s.1.up ≠ [] →
      ∃ s' : Desk Nat Nat Nat Nat × Desk Nat Nat Nat Nat,
        s'.1.up ≠ [] ∧ J.rank.lt (J.measure s') (J.measure s) := by
    rintro ⟨a₁, a₂⟩ full
    cases q : a₁.up with
    | nil => exact absurd q full
    | cons x xs =>
      let b₁ : Desk Nat Nat Nat Nat :=
        { a₁ with up := a₁.up.drop 1, trace := { a₁.trace with up := a₁.trace.up ++ [x] } }
      have gave : echo.up.give a₁ (some x) b₁ := ⟨by rw [q]; rfl, rfl⟩
      let b₂ : Desk Nat Nat Nat Nat :=
        { a₂.feed (fun x => (([] : List Nat), [x])) [x] with
          trace := { a₂.trace with below := a₂.trace.below ++ [x] } }
      have took : caller.takeBelow a₂ 0#u64 [x] true b₂ := ⟨rfl, rfl⟩
      have up := (J.up.hear (now := 0#u64) (Gives.some ⟨some x, gave, rfl⟩ (Gives.nil b₁)) took).2
        (Or.inl (by simp))
      cases r : b₂.down with
      | nil => simp [b₂, Desk.feed] at r
      | cons y ys =>
        let c₂ : Desk Nat Nat Nat Nat :=
          { b₂ with down := b₂.down.drop 1
                    trace := { b₂.trace with down := b₂.trace.down ++ [y] } }
        have gave₂ : caller.down.give b₂ (some y) c₂ := ⟨by rw [r]; rfl, rfl⟩
        let c₁ : Desk Nat Nat Nat Nat :=
          { b₁.feed (fun w => ([w], ([] : List Nat))) [y] with
            trace := { b₁.trace with above := b₁.trace.above ++ [y] } }
        have took₂ : echo.takeAbove b₁ 0#u64 [y] true c₁ := ⟨rfl, rfl⟩
        have down :=
          (J.up.back (now := 0#u64) (Gives.some ⟨some y, gave₂, rfl⟩ (Gives.nil c₂)) took₂).2
            (Or.inl (by simp))
        exact ⟨(c₁, c₂), by simp [c₁, Desk.feed], J.rank.trans down up⟩
  have ends : ∀ k, ∀ s : Desk Nat Nat Nat Nat × Desk Nat Nat Nat Nat,
      s.1.up ≠ [] → J.measure s = k → False := fun k =>
    J.rank.wf.induction
      (C := fun k => ∀ s : Desk Nat Nat Nat Nat × Desk Nat Nat Nat Nat,
        s.1.up ≠ [] → J.measure s = k → False) k (fun k ih s full e => by
      obtain ⟨s', full', h⟩ := round s full
      exact ih (J.measure s') (e ▸ h) s' full' rfl)
  exact ends _ (⟨[0], [], ⟨[], [], [], []⟩⟩, ⟨[], [], ⟨[], [], [], []⟩⟩) (by simp) rfl

/-! ### A machine with a timer, built from transitions

`Example.echoSpec` (`ExampleSpec.lean`) is built with `Spec.ofTransitions`:
at tick one a byte held upward is returned downward. It meets the law, with
`Spec.Takes.le` carrying `above_news` from one input to a whole step. -/

/-- The echo's timer work lowers `news` when it does something. -/
theorem timer_falls {a a' : Example.Held} {now : U64} {did : Bool}
    (t : Example.echoTick a now did a') :
    (Rank.four Example.natRank Example.natRank Rank.unit Rank.unit).Falls (did = true)
      (Example.occupied a'.up, ((Example.occupied a'.down, ()), ()))
      (Example.occupied a.up, ((Example.occupied a.down, ()), ())) := by
  unfold Example.echoTick at t
  split at t
  · rename_i pending
    obtain ⟨rfl, rfl⟩ := t
    refine Rank.Falls.of_lt (Rank.four_lt_news ?_)
    exact (Example.emptied a.up).2 (Option.isSome_iff_ne_none.mpr pending.1)
  · obtain ⟨rfl, rfl⟩ := t
    exact Rank.Falls.same _ _ (by simp)

/-- The echo's rank: the byte held upward is news, the byte held downward a
call. -/
def timerTiers : Tiers Example.Held where
  Knews := Nat
  Kcalls := Nat
  Kanswers := Unit
  Krest := Unit
  rnews := Example.natRank
  rcalls := Example.natRank
  ranswers := Rank.unit
  rrest := Rank.unit
  news a := Example.occupied a.up
  calls a := Example.occupied a.down
  answers _ := ()
  rest _ := ()

def timerAnswers : Answers Example.echoSpec timerTiers where
  unasked _ := True
  reply _ := False
  takeBelow h := timer_falls (Spec.Takes.ticks h)
  takeAbove h := timer_falls (Spec.Takes.ticks h)
  above_news h :=
    Spec.Takes.le (r := timerTiers.rnews) (μ := timerTiers.news) (fun _ => True)
      (fun _ _ one => by
        obtain ⟨-, rfl⟩ := one
        exact Or.inr rfl)
      (fun t => Rank.lex_le_fst (timer_falls t).1) h (fun _ _ => trivial)
  below_reply := by
    intro a now xs did a' _ some replies
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs some
    exact (replies x hx).elim
  giveUp := by
    rintro a x _ ⟨e, rfl⟩
    exact Or.inl ((Example.emptied a.up).2 (by simp [← e]))
  giveUp_unasked := by
    rintro a x _ ⟨e, rfl⟩ -
    exact (Example.emptied a.up).2 (by simp [← e])
  giveDown := by
    rintro a y _ ⟨e, rfl⟩
    exact Or.inr ⟨rfl, Or.inr rfl, (Example.emptied a.down).2 (by simp [← e])⟩

#print axioms timerAnswers
#print axioms echo_caller_no_joint
#print axioms desk_not_calm
#print axioms threeJoint
#print axioms threeAnswers
#print axioms refused_returns

end Answers.Worked

end Machines
