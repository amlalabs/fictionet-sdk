module
public import Http1Engine.Lemmas.LengthBody.Frame
@[expose] public section

/-! # What a call of an entry point is made of

`entry_below` and `entry_above`: every call of the two `SM::step` entry
points that returns is the clock step `time`, then the engine's own atomic
steps in the order the step and settle loops make them, and the items those
steps take are exactly the ones the source handed out, in order.

A run is built as a list of steps (`Run`): each entry is the step's kind,
its payload and the state after it. `Run.append` joins two runs, and
`Run.steps` reads a run as the functions `Nat → _` the theorems state.
`Feeds` is the same for what a source hands out. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

/-! ## Runs -/

section Runs

variable {S X : Type}

/-- A run of the step relation `R` from `s` to `s'`: each entry is a step's
kind, its payload and the state after it. -/
inductive Run (R : S → Nat → X → S → Prop) : S → List (Nat × X × S) → S → Prop
  | nil (s : S) : Run R s [] s
  | cons {s s1 s' : S} {k : Nat} {x : X} {l : List (Nat × X × S)} :
      R s k x s1 → Run R s1 l s' → Run R s ((k, x, s1) :: l) s'

/-- Two runs, one after the other. -/
theorem Run.append {R : S → Nat → X → S → Prop} {s s1 s2 : S} {l1 l2 : List (Nat × X × S)}
    (h1 : Run R s l1 s1) (h2 : Run R s1 l2 s2) : Run R s (l1 ++ l2) s2 := by
  revert h2
  induction h1 with
  | nil => exact id
  | cons r _ ih => intro h2; exact .cons r (ih h2)

/-- The `i`-th item of a list, `d` past its end. -/
def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth d l i

/-- The state before the `i`-th step of a run from `s`. -/
def stOf (s : S) : List (Nat × X × S) → Nat → S
  | _, 0 => s
  | [], _ + 1 => s
  | e :: l, i + 1 => stOf e.2.2 l i

/-- A run read as functions: step `i` goes from `stOf s l i` to
`stOf s l (i + 1)`, with the kind and payload of entry `i`. -/
theorem Run.steps {R : S → Nat → X → S → Prop} (d : Nat × X × S) {s s' : S}
    {l : List (Nat × X × S)} (h : Run R s l s') :
    (∀ i < l.length, R (stOf s l i) (nth d l i).1 (nth d l i).2.1 (stOf s l (i + 1))) ∧
      stOf s l l.length = s' := by
  induction h with
  | nil => exact ⟨fun i hi => by simp at hi, rfl⟩
  | cons r _ ih =>
    refine ⟨fun i hi => ?_, ih.2⟩
    cases i with
    | zero => simpa only [stOf, nth, Nat.zero_add] using r
    | succ i => simpa only [stOf, nth] using ih.1 i (by simpa using hi)

/-- The indices of a list's items that meet `p`, mapped through `nth`, are
the list filtered by `p`. -/
theorem range_filter_map {α β : Type} (d : α) (p : α → Bool) (g : α → β) :
    ∀ l : List α,
      ((List.range l.length).filter (fun i => p (nth d l i))).map (fun i => g (nth d l i)) =
        (l.filter p).map g
  | [] => by simp
  | a :: l => by
    have ih := range_filter_map d p g l
    have hs : ∀ i, nth d (a :: l) (i + 1) = nth d l i := fun _ => rfl
    have h0 : nth d (a :: l) 0 = a := rfl
    simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons, h0, List.filter_map,
      Function.comp_def, hs]
    cases hp : p a <;> simp [List.map_map, Function.comp_def, hs, h0, ih]

end Runs

/-! ## Sources -/

/-- `next` handed out the items `l` from `i`, in order, and ended at `i'`. -/
inductive Feeds {I α : Type} (next : I → Result (Option α × I)) : I → List α → I → Prop
  | nil (i : I) : Feeds next i [] i
  | cons {i i1 i' : I} {a : α} {l : List α} :
      next i = ok (some a, i1) → Feeds next i1 l i' → Feeds next i (a :: l) i'

/-- What a source handed out, read as the sequence of its positions. -/
theorem Feeds.fn {I α : Type} {next : I → Result (Option α × I)} {i i' : I} {l : List α}
    (h : Feeds next i l i') :
    ∃ ss : Nat → I, ss 0 = i ∧ ss l.length = i' ∧
      ∀ k (hk : k < l.length), next (ss k) = ok (some l[k], ss (k + 1)) := by
  induction h with
  | nil i => exact ⟨fun _ => i, rfl, rfl, fun k hk => by simp at hk⟩
  | @cons i i1 i' a l hn _ ih =>
    obtain ⟨ss, h0, hl, hs⟩ := ih
    refine ⟨fun k => match k with | 0 => i | k + 1 => ss k, rfl, by simpa using hl, ?_⟩
    intro k hk
    cases k with
    | zero => simpa [h0] using hn
    | succ k => simpa using hs k (by simpa using hk)

theorem entry_admissible4 {α β δ ε : Sort _} {γ : Type} (P : α → β → δ → ε → γ → Prop) :
    Lean.Order.admissible
      (fun f : α → β → δ → ε → Result γ => ∀ a b d e, Ok (f a b d e) (P a b d e)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply
    (fun a (g : β → δ → ε → Result γ) => ∀ b d e, Ok (g b d e) (P a b d e)) a
    (Ok.admissible3 (P a))

/-! ## The engine's steps -/

section Engine

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- The steps of a call on the input side: `time` (kind 0), `take_below`
under `room_below` (kind 1), `advance` (kind 2). -/
def StepBelow (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (k : Nat)
    (x : fictionet_core.Time × fictionet_interface_byte_stream.Event B × Bool)
    (s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  match k with
  | 0 => rules.Http1.time aR aM cB hH kK cC s x.1 = ok s'
  | 1 => rules.Http1.room_below aR aM cB hH kK cC s = ok true ∧
         rules.Http1.take_below aR aM cB hH kK cC s x.2.1 = ok s'
  | 2 => rules.Http1.advance aR aM cB hH kK cC s = ok (x.2.2, s')
  | _ => False

/-- The steps of a call on the application side: `time` (kind 0), `advance`
(kind 2), `command` under `takes_command` (kind 3). -/
def StepAbove (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (k : Nat)
    (x : fictionet_core.Time × Command B H × Bool)
    (s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  match k with
  | 0 => rules.Http1.time aR aM cB hH kK cC s x.1 = ok s'
  | 2 => rules.Http1.advance aR aM cB hH kK cC s = ok (x.2.2, s')
  | 3 => rules.Http1.takes_command aR aM cB hH kK cC s = ok true ∧
         rules.Http1.command aR aM cB hH kK cC s x.2.1 = ok s'
  | _ => False

/-- `settle_loop` is a run of `advance` steps, for any step relation that
counts an `advance` as a step of kind 2. -/
theorem settle_loop_run {X : Type}
    (R : Http1 B H K C HEAD LINES PENDING USER WIRE → Nat → X →
      Http1 B H K C HEAD LINES PENDING USER WIRE → Prop)
    (mk : Bool → X)
    (hR : ∀ s d s', rules.Http1.advance aR aM cB hH kK cC s = ok (d, s') → R s 2 (mk d) s') :
    ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (did : Bool),
      Ok (Http1.settle_loop aR aM cB hH kK cC s did)
        (fun r => ∃ l, Run R s l r.2 ∧ ∀ e ∈ l, e.1 = 2) := by
  apply Http1.settle_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s did, Ok (f s did) (fun (r : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) => ∃ l, Run R s l r.2 ∧ ∀ e ∈ l, e.1 = 2))
  · exact Ok.admissible2 (fun s _ (r : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) => ∃ l, Run R s l r.2 ∧ ∀ e ∈ l, e.1 = 2)
  · intro f ih s did r h
    dsimp only at h
    simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at h
    obtain ⟨b, s1, ha, h⟩ := h
    split at h
    · obtain ⟨l, hl, hk⟩ := ih s1 true r h
      exact ⟨(2, mk b, s1) :: l, .cons (hR _ _ _ ha) hl, by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact hk e he⟩
    · rw [ok_eq_ok] at h
      subst h
      exact ⟨[(2, mk b, s1)], .cons (hR _ _ _ ha) (.nil _), by simp⟩

/-- The items a run on the input side took. -/
def takenBelow (l : List (Nat × (fictionet_core.Time × fictionet_interface_byte_stream.Event B ×
    Bool) × Http1 B H K C HEAD LINES PENDING USER WIRE)) :
    List (fictionet_interface_byte_stream.Event B) :=
  (l.filter fun e => e.1 = 1).map fun e => e.2.1.2.1

/-- The commands a run on the application side took. -/
def takenAbove (l : List (Nat × (fictionet_core.Time × Command B H × Bool) ×
    Http1 B H K C HEAD LINES PENDING USER WIRE)) : List (Command B H) :=
  (l.filter fun e => e.1 = 3).map fun e => e.2.1.2.1

/-- The input side's step loop: rounds of `take_below` under `room_below`
on an item from the source, each followed by a settle; it stops when
`room_below` says no (the source untouched) or the source has no item. -/
theorem step_loop_below_run {I : Type}
    (inst : fictionet_codec.machine.Source I
      (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B))) :
    ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (src : I) (did : Bool),
      Ok (Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop aR aM cB hH kK cC inst s src did)
        (fun r => ∃ l mid, Run (StepBelow aR aM cB hH kK cC) s l r.1 ∧
          Feeds inst.next src (takenBelow l) mid ∧
          (r.2.1 = mid ∨ inst.next mid = ok (none, r.2.1))) := by
  apply Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop.fixpoint_induct aR aM cB hH kK cC
    inst (motive := fun f => ∀ s src did, Ok (f s src did) (fun (r : Http1 B H K C HEAD LINES PENDING USER WIRE × I × Bool) => ∃ l mid,
      Run (StepBelow aR aM cB hH kK cC) s l r.1 ∧ Feeds inst.next src (takenBelow l) mid ∧
      (r.2.1 = mid ∨ inst.next mid = ok (none, r.2.1))))
  · exact Ok.admissible3 (fun s src _ (r : Http1 B H K C HEAD LINES PENDING USER WIRE × I × Bool) => ∃ l mid,
      Run (StepBelow aR aM cB hH kK cC) s l r.1 ∧ Feeds inst.next src (takenBelow l) mid ∧
      (r.2.1 = mid ∨ inst.next mid = ok (none, r.2.1)))
  · intro f ih s src did r h
    dsimp only at h
    simp only [bind_eq_ok] at h
    obtain ⟨b, hroom, h⟩ := h
    split at h
    · rename_i hb
      subst hb
      simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at h
      obtain ⟨o, src1, hnext, h⟩ := h
      split at h
      · rw [ok_eq_ok] at h
        subst h
        exact ⟨[], src, .nil _, .nil _, Or.inr hnext⟩
      · rename_i u
        simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at h
        obtain ⟨s1, htake, d1, s2, hset, h⟩ := h
        obtain ⟨ls, hls, hks⟩ := settle_loop_run aR aM cB hH kK cC
          (StepBelow aR aM cB hH kK cC) (fun d => (0#u64, .Closed, d))
          (fun _ _ _ ha => ha) s1 false (d1, s2) hset
        obtain ⟨lr, mid, hlr, hfeed, hend⟩ := ih s2 src1 true r h
        refine ⟨(1, (0#u64, u, false), s1) :: (ls ++ lr), mid,
          .cons ⟨hroom, htake⟩ (hls.append hlr), ?_, hend⟩
        have hnil : ls.filter (fun e => e.1 = 1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          simp [hks e he]
        have htk : takenBelow ((1, (0#u64, u, false), s1) :: (ls ++ lr)) = u :: takenBelow lr := by
          simp only [takenBelow, List.filter_cons, List.filter_append, hnil]
          simp
        rw [htk]
        exact .cons hnext hfeed
    · rw [ok_eq_ok] at h
      subst h
      exact ⟨[], src, .nil _, .nil _, Or.inl rfl⟩

/-- The application side's step loop: while `going`, a command from the
source under `takes_command`, then `takes_command` again; it stops when
`takes_command` says no (the source untouched) or the source has no item. -/
theorem step_loop_above_run {J : Type}
    (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H))) :
    ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (src : J) (did going : Bool),
      Ok (Http1.Insts.Fictionet_codecMachineSMDownCommand.step_loop aR aM cB hH kK cC inst
          s src did going)
        (fun r => (going = false → r.1 = s ∧ r.2.1 = src) ∧
          (going = true → rules.Http1.takes_command aR aM cB hH kK cC s = ok true →
            ∃ l mid, Run (StepAbove aR aM cB hH kK cC) s l r.1 ∧
              Feeds inst.next src (takenAbove l) mid ∧
              (r.2.1 = mid ∨ inst.next mid = ok (none, r.2.1)))) := by
  apply Http1.Insts.Fictionet_codecMachineSMDownCommand.step_loop.fixpoint_induct aR aM cB hH kK
    cC inst (motive := fun f => ∀ s src did going, Ok (f s src did going) (fun (r : Http1 B H K C HEAD LINES PENDING USER WIRE × J × Bool) =>
      (going = false → r.1 = s ∧ r.2.1 = src) ∧
      (going = true → rules.Http1.takes_command aR aM cB hH kK cC s = ok true →
        ∃ l mid, Run (StepAbove aR aM cB hH kK cC) s l r.1 ∧
          Feeds inst.next src (takenAbove l) mid ∧
          (r.2.1 = mid ∨ inst.next mid = ok (none, r.2.1)))))
  · exact entry_admissible4 (fun s src _ going (r : Http1 B H K C HEAD LINES PENDING USER WIRE × J × Bool) =>
      (going = false → r.1 = s ∧ r.2.1 = src) ∧
      (going = true → rules.Http1.takes_command aR aM cB hH kK cC s = ok true →
        ∃ l mid, Run (StepAbove aR aM cB hH kK cC) s l r.1 ∧
          Feeds inst.next src (takenAbove l) mid ∧
          (r.2.1 = mid ∨ inst.next mid = ok (none, r.2.1))))
  · intro f ih s src did going r h
    dsimp only at h
    cases going with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      subst h
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by simp)⟩
    | true =>
      refine ⟨fun h => absurd h (by simp), fun _ htc => ?_⟩
      simp only [↓reduceIte, bind_eq_ok, Prod.exists, uncurry_apply_pair] at h
      obtain ⟨o, src1, hnext, h⟩ := h
      split at h
      · obtain ⟨h1, h2⟩ := (ih s src1 did false r h).1 rfl
        rw [h1, h2]
        exact ⟨[], src, .nil _, .nil _, Or.inr hnext⟩
      · rename_i d
        simp only [bind_eq_ok] at h
        obtain ⟨s1, hcmd, going1, htc1, h⟩ := h
        have hstep : StepAbove aR aM cB hH kK cC s 3 (0#u64, d, false) s1 := ⟨htc, hcmd⟩
        have htk : ∀ l, takenAbove ((3, (0#u64, d, false), s1) :: l) = d :: takenAbove l := by
          intro l; simp [takenAbove]
        cases going1 with
        | false =>
          obtain ⟨h1, h2⟩ := (ih s1 src1 true false r h).1 rfl
          refine ⟨[(3, (0#u64, d, false), s1)], src1, ?_, ?_, Or.inl h2⟩
          · rw [h1]; exact .cons hstep (.nil _)
          · rw [htk]; exact .cons hnext (.nil _)
        | true =>
          obtain ⟨l, mid, hl, hfeed, hend⟩ := (ih s1 src1 true true r h).2 rfl htc1
          refine ⟨(3, (0#u64, d, false), s1) :: l, mid, .cons hstep hl, ?_, hend⟩
          rw [htk]
          exact .cons hnext hfeed

end Engine

theorem entry_below
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C) :
    ∀ (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (I : Type)
       (inst : fictionet_codec.machine.Source I
         (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
       (src src' : I) (w : Option fictionet_core.Time),
       Http1.Insts.Fictionet_codecMachineSMUpEvent.step aR aM cB hH kK cC inst s t src = ok (w, s', src') →
       ∃ (L : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
         (now : Nat → fictionet_core.Time) (ev : Nat → fictionet_interface_byte_stream.Event B)
         (did : Nat → Bool) (items : List (fictionet_interface_byte_stream.Event B)) (ss : Nat → I),
         0 < L ∧ st 0 = s ∧ st L = s' ∧ kind 0 = 0 ∧ now 0 = t ∧
         (∀ i < L, match kind i with
           | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
           | 1 => rules.Http1.room_below aR aM cB hH kK cC (st i) = ok true ∧
                  rules.Http1.take_below aR aM cB hH kK cC (st i) (ev i) = ok (st (i + 1))
           | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
           | _ => False) ∧
         ((List.range L).filter fun i => kind i = 1).map ev = items ∧
         ss 0 = src ∧
         (∀ k (hk : k < items.length), inst.next (ss k) = ok (some items[k], ss (k + 1))) ∧
         (src' = ss items.length ∨ inst.next (ss items.length) = ok (none, src')) := by
  intro s s' t I inst src src' w h
  unfold Http1.Insts.Fictionet_codecMachineSMUpEvent.step at h
  simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at h
  obtain ⟨s1, htime, s2, src2, did0, hloop, b, s3, hset, did1, -, h⟩ := h
  have hend : s' = s3 ∧ src' = src2 := by
    split at h
    · rw [ok_eq_ok] at h
      simp only [Prod.mk.injEq] at h
      exact ⟨h.2.1.symm, h.2.2.symm⟩
    · simp only [bind_eq_ok, ok_eq_ok, Prod.mk.injEq] at h
      obtain ⟨_, -, -, h1, h2⟩ := h
      exact ⟨h1.symm, h2.symm⟩
  rw [hend.1, hend.2]
  obtain ⟨lr, mid, hlr, hfeed, hsrc⟩ :=
    step_loop_below_run aR aM cB hH kK cC inst s1 src false (s2, src2, did0) hloop
  obtain ⟨ls, hls, hks⟩ := settle_loop_run aR aM cB hH kK cC
    (StepBelow aR aM cB hH kK cC) (fun d => (0#u64, .Closed, d))
    (fun _ _ _ ha => ha) s2 false (b, s3) hset
  let l := (0, (t, fictionet_interface_byte_stream.Event.Closed, false), s1) :: (lr ++ ls)
  have hrun : Run (StepBelow aR aM cB hH kK cC) s l s3 := .cons htime (hlr.append hls)
  let d0 : Nat × (fictionet_core.Time × fictionet_interface_byte_stream.Event B × Bool) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE := (0, (t, .Closed, false), s)
  obtain ⟨hsteps, hlast⟩ := hrun.steps d0
  have hnil : ls.filter (fun e => e.1 = 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp [hks e he]
  have htk : takenBelow l = takenBelow lr := by
    simp only [l, takenBelow, List.filter_cons, List.filter_append, hnil]
    simp
  have hitems : ((List.range l.length).filter fun i => (nth d0 l i).1 = 1).map
      (fun i => (nth d0 l i).2.1.2.1) = takenBelow lr := by
    rw [← htk]
    exact range_filter_map d0 (fun e => decide (e.1 = 1)) (fun e => e.2.1.2.1) l
  obtain ⟨ss, hs0, hsl, hss⟩ := hfeed.fn
  refine ⟨l.length, stOf s l, fun i => (nth d0 l i).1, fun i => (nth d0 l i).2.1.1,
    fun i => (nth d0 l i).2.1.2.1, fun i => (nth d0 l i).2.1.2.2, takenBelow lr, ss,
    by simp [l], rfl, hlast, rfl, rfl, ?_, hitems, hs0, hss, ?_⟩
  · intro i hi
    exact hsteps i hi
  · rw [hsl]; exact hsrc

theorem entry_above
    {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C) :
    ∀ (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (J : Type)
       (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H)))
       (src src' : J) (w : Option fictionet_core.Time),
       Http1.Insts.Fictionet_codecMachineSMDownCommand.step aR aM cB hH kK cC inst s t src
         = ok (w, s', src') →
       ∃ (L : Nat) (st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE) (kind : Nat → Nat)
         (now : Nat → fictionet_core.Time) (cmd : Nat → Command B H)
         (did : Nat → Bool) (items : List (Command B H)) (ss : Nat → J),
         0 < L ∧ st 0 = s ∧ st L = s' ∧ kind 0 = 0 ∧ now 0 = t ∧
         (∀ i < L, match kind i with
           | 0 => rules.Http1.time aR aM cB hH kK cC (st i) (now i) = ok (st (i + 1))
           | 2 => rules.Http1.advance aR aM cB hH kK cC (st i) = ok (did i, st (i + 1))
           | 3 => rules.Http1.takes_command aR aM cB hH kK cC (st i) = ok true ∧
                  rules.Http1.command aR aM cB hH kK cC (st i) (cmd i) = ok (st (i + 1))
           | _ => False) ∧
         ((List.range L).filter fun i => kind i = 3).map cmd = items ∧
         ss 0 = src ∧
         (∀ k (hk : k < items.length), inst.next (ss k) = ok (some items[k], ss (k + 1))) ∧
         (src' = ss items.length ∨ inst.next (ss items.length) = ok (none, src')) := by
  intro s s' t J inst src src' w h
  unfold Http1.Insts.Fictionet_codecMachineSMDownCommand.step at h
  simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at h
  obtain ⟨s1, htime, going, hgo, s2, src2, did0, hloop, b, s3, hset, did1, -, h⟩ := h
  have hend : s' = s3 ∧ src' = src2 := by
    split at h
    · rw [ok_eq_ok] at h
      simp only [Prod.mk.injEq] at h
      exact ⟨h.2.1.symm, h.2.2.symm⟩
    · simp only [bind_eq_ok, ok_eq_ok, Prod.mk.injEq] at h
      obtain ⟨_, -, -, h1, h2⟩ := h
      exact ⟨h1.symm, h2.symm⟩
  rw [hend.1, hend.2]
  have hloopr := step_loop_above_run aR aM cB hH kK cC inst s1 src false going
    (s2, src2, did0) hloop
  obtain ⟨lr, mid, hlr, hfeed, hsrc⟩ : ∃ l mid, Run (StepAbove aR aM cB hH kK cC) s1 l s2 ∧
      Feeds inst.next src (takenAbove l) mid ∧ (src2 = mid ∨ inst.next mid = ok (none, src2)) := by
    cases going with
    | false =>
      obtain ⟨h1, h2⟩ := hloopr.1 rfl
      dsimp only at h1 h2
      subst h1 h2
      exact ⟨[], src2, .nil _, .nil _, Or.inl rfl⟩
    | true => exact hloopr.2 rfl hgo
  obtain ⟨ls, hls, hks⟩ := settle_loop_run aR aM cB hH kK cC
    (StepAbove aR aM cB hH kK cC) (fun d => (0#u64, .Close, d))
    (fun _ _ _ ha => ha) s2 false (b, s3) hset
  let l := (0, (t, Command.Close, false), s1) :: (lr ++ ls)
  have hrun : Run (StepAbove aR aM cB hH kK cC) s l s3 := .cons htime (hlr.append hls)
  let d0 : Nat × (fictionet_core.Time × Command B H × Bool) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE := (0, (t, .Close, false), s)
  obtain ⟨hsteps, hlast⟩ := hrun.steps d0
  have hnil : ls.filter (fun e => e.1 = 3) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp [hks e he]
  have htk : takenAbove l = takenAbove lr := by
    simp only [l, takenAbove, List.filter_cons, List.filter_append, hnil]
    simp
  have hitems : ((List.range l.length).filter fun i => (nth d0 l i).1 = 3).map
      (fun i => (nth d0 l i).2.1.2.1) = takenAbove lr := by
    rw [← htk]
    exact range_filter_map d0 (fun e => decide (e.1 = 3)) (fun e => e.2.1.2.1) l
  obtain ⟨ss, hs0, hsl, hss⟩ := hfeed.fn
  refine ⟨l.length, stOf s l, fun i => (nth d0 l i).1, fun i => (nth d0 l i).2.1.1,
    fun i => (nth d0 l i).2.1.2.1, fun i => (nth d0 l i).2.1.2.2, takenAbove lr, ss,
    by simp [l], rfl, hlast, rfl, rfl, ?_, hitems, hs0, hss, ?_⟩
  · intro i hi
    exact hsteps i hi
  · rw [hsl]; exact hsrc

end Http1EngineLengthBody

#print axioms Http1EngineLengthBody.entry_below
#print axioms Http1EngineLengthBody.entry_above
