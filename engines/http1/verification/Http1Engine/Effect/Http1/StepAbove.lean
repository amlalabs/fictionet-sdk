module
public import Http1Engine.Effect.Http1.SettleLoop
@[expose] public section

/-! # Effect lemma for `Http1.SMDownCommand.step` and `step_loop` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `Http1.SMDownCommand.step`. -/
inductive StepAboveRun {J : Type}
    (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H)))
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time)
    (src src' : J) (w : Option fictionet_core.Time) : Prop where
  | progressed (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE) (going did0 b : Bool)
      (htime : rules.Http1.time aR aM cB hH kK cC s t = ok s1)
      (hgo : rules.Http1.takes_command aR aM cB hH kK cC s1 = ok going)
      (hloop : Http1.Insts.Fictionet_codecMachineSMDownCommand.step_loop aR aM cB hH kK cC inst s1 src false going =
        ok (s2, src', did0))
      (hset : Http1.settle aR aM cB hH kK cC s2 = ok (b, s'))
      (hdid : (b || did0) = true) (hw : w = some t)
  | idle (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE) (going : Bool)
      (htime : rules.Http1.time aR aM cB hH kK cC s t = ok s1)
      (hgo : rules.Http1.takes_command aR aM cB hH kK cC s1 = ok going)
      (hloop : Http1.Insts.Fictionet_codecMachineSMDownCommand.step_loop aR aM cB hH kK cC inst s1 src false going =
        ok (s2, src', false))
      (hset : Http1.settle aR aM cB hH kK cC s2 = ok (false, s'))
      (hwake : rules.Http1.wake aR aM cB hH kK cC s' = ok w)

/-- Two-way effect lemma for `Http1.SMDownCommand.step`. -/
theorem step_above_iff {J : Type}
    (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H)))
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time)
    (src src' : J) (w : Option fictionet_core.Time) :
    Http1.Insts.Fictionet_codecMachineSMDownCommand.step aR aM cB hH kK cC inst s t src = ok (w, s', src') ↔
      StepAboveRun aR aM cB hH kK cC inst s s' t src src' w := by
  unfold Http1.Insts.Fictionet_codecMachineSMDownCommand.step
  constructor
  · intro h
    simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at h
    obtain ⟨s1, htime, h⟩ := h
    obtain ⟨going, hgo, h⟩ := h
    obtain ⟨s2, h⟩ := h
    obtain ⟨src2, h⟩ := h
    obtain ⟨did0, hloop, h⟩ := h
    obtain ⟨b, h⟩ := h
    obtain ⟨s3, hset, h⟩ := h
    obtain ⟨did1, hdid1, h⟩ := h
    have hdid1_eq : did1 = (b || did0) := by
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, ok_eq_ok] at hdid1 <;>
        simpa using hdid1.symm
    subst hdid1_eq
    split at h
    · rename_i hdt
      simp only [ok_eq_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .progressed s1 s2 going did0 b htime hgo hloop hset hdt rfl
    · rename_i hdf
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hdf
      obtain ⟨rfl, rfl⟩ := hdf
      simp only [bind_eq_ok, ok_eq_ok, Prod.mk.injEq] at h
      obtain ⟨o, hwake, heq⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact .idle s1 s2 going htime hgo hloop hset hwake
  · intro h
    cases h with
    | progressed s1 s2 going did0 b htime hgo hloop hset hdid hw =>
      have hdid1 : (if b = true then ok true else ok did0) = ok true := by
        cases b <;> simp_all
      simp [htime, hgo, hloop, hset, hdid1, hw]
    | idle s1 s2 going htime hgo hloop hset hwake =>
      simp [htime, hgo, hloop, hset, hwake]

/-- The commands a run on the application side took. -/
def takenAbove (l : List (Nat × AbovePay B H × Http1 B H K C HEAD LINES PENDING USER WIRE)) :
    List (Command B H) :=
  (l.filter fun e => e.1 = 3).map fun e => e.2.1.cmd

/-- Postcondition of `step_loop` on the application side. -/
structure LoopAbovePost {J : Type}
    (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H)))
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (src src' mid : J)
    (l : List (Nat × AbovePay B H × Http1 B H K C HEAD LINES PENDING USER WIRE)) : Prop where
  run : Run (StepAbove aR aM cB hH kK cC) s l s'
  feeds : Feeds inst.next src (takenAbove l) mid
  src_end : src' = mid ∨ inst.next mid = ok (none, src')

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
            ∃ l mid, LoopAbovePost aR aM cB hH kK cC inst s r.1 src r.2.1 mid l)) := by
  apply Http1.Insts.Fictionet_codecMachineSMDownCommand.step_loop.fixpoint_induct aR aM cB hH kK
    cC inst (motive := fun f => ∀ s src did going, Ok (f s src did going)
      (fun (r : Http1 B H K C HEAD LINES PENDING USER WIRE × J × Bool) =>
        (going = false → r.1 = s ∧ r.2.1 = src) ∧
        (going = true → rules.Http1.takes_command aR aM cB hH kK cC s = ok true →
          ∃ l mid, LoopAbovePost aR aM cB hH kK cC inst s r.1 src r.2.1 mid l)))
  · exact entry_admissible4
      (fun s src _ going (r : Http1 B H K C HEAD LINES PENDING USER WIRE × J × Bool) =>
        (going = false → r.1 = s ∧ r.2.1 = src) ∧
        (going = true → rules.Http1.takes_command aR aM cB hH kK cC s = ok true →
          ∃ l mid, LoopAbovePost aR aM cB hH kK cC inst s r.1 src r.2.1 mid l))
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
      obtain ⟨o, h⟩ := h
      obtain ⟨src1, hnext, h⟩ := h
      split at h
      · obtain ⟨h1, h2⟩ := (ih s src1 did false r h).1 rfl
        rw [h1, h2]
        exact ⟨[], src, { run := .nil _, feeds := .nil _, src_end := Or.inr hnext }⟩
      · rename_i d
        simp only [bind_eq_ok] at h
        obtain ⟨s1, hcmd, h⟩ := h
        obtain ⟨going1, htc1, h⟩ := h
        have hstep : StepAbove aR aM cB hH kK cC s 3 { now := 0#u64, cmd := d, did := false } s1 :=
          ⟨htc, hcmd⟩
        have htk : ∀ l, takenAbove ((3, { now := 0#u64, cmd := d, did := false }, s1) :: l) =
            d :: takenAbove l := by
          intro l; simp [takenAbove]
        cases going1 with
        | false =>
          obtain ⟨h1, h2⟩ := (ih s1 src1 true false r h).1 rfl
          refine ⟨[(3, { now := 0#u64, cmd := d, did := false }, s1)], src1, {
            run := by rw [h1]; exact .cons hstep (.nil _)
            feeds := by rw [htk]; exact .cons hnext (.nil _)
            src_end := Or.inl h2
          }⟩
        | true =>
          obtain ⟨l, mid, hpost⟩ := (ih s1 src1 true true r h).2 rfl htc1
          refine ⟨(3, { now := 0#u64, cmd := d, did := false }, s1) :: l, mid, {
            run := .cons hstep hpost.run
            feeds := by rw [htk]; exact .cons hnext hpost.feeds
            src_end := hpost.src_end
          }⟩

/-- Trace data returned by a step from above. -/
structure EntryAboveData (B H K C J : Type) (HEAD LINES PENDING USER WIRE : Usize) where
  len : Nat
  st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE
  kind : Nat → Nat
  now : Nat → fictionet_core.Time
  cmd : Nat → Command B H
  did : Nat → Bool
  items : List (Command B H)
  ss : Nat → J

/-- Postcondition of a step from above on its trace data. -/
structure EntryAbovePost
    {B H K C J : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H)))
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time)
    (src src' : J) (d : EntryAboveData B H K C J HEAD LINES PENDING USER WIRE) : Prop where
  pos : 0 < d.len
  st0 : d.st 0 = s
  stL : d.st d.len = s'
  kind0 : d.kind 0 = 0
  now0 : d.now 0 = t
  steps : ∀ i < d.len, match d.kind i with
    | 0 => rules.Http1.time aR aM cB hH kK cC (d.st i) (d.now i) = ok (d.st (i + 1))
    | 2 => rules.Http1.advance aR aM cB hH kK cC (d.st i) = ok (d.did i, d.st (i + 1))
    | 3 => rules.Http1.takes_command aR aM cB hH kK cC (d.st i) = ok true ∧
           rules.Http1.command aR aM cB hH kK cC (d.st i) (d.cmd i) = ok (d.st (i + 1))
    | _ => False
  items_eq : ((List.range d.len).filter fun i => d.kind i = 3).map d.cmd = d.items
  ss0 : d.ss 0 = src
  feeds : ∀ k (hk : k < d.items.length), inst.next (d.ss k) = ok (some d.items[k], d.ss (k + 1))
  src_end : src' = d.ss d.items.length ∨ inst.next (d.ss d.items.length) = ok (none, src')

private theorem entry_above_build {J : Type}
    (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H)))
    {s s1 s2 s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {t : fictionet_core.Time}
    {src src' : J} {going did0 b : Bool}
    (htime : rules.Http1.time aR aM cB hH kK cC s t = ok s1)
    (hgo : rules.Http1.takes_command aR aM cB hH kK cC s1 = ok going)
    (hloop : Http1.Insts.Fictionet_codecMachineSMDownCommand.step_loop aR aM cB hH kK cC inst s1 src false going =
      ok (s2, src', did0))
    (hset : Http1.settle aR aM cB hH kK cC s2 = ok (b, s')) :
    ∃ d : EntryAboveData B H K C J HEAD LINES PENDING USER WIRE,
      EntryAbovePost aR aM cB hH kK cC inst s s' t src src' d := by
  have hloopr := step_loop_above_run aR aM cB hH kK cC inst s1 src false going
    (s2, src', did0) hloop
  obtain ⟨lr, mid, hpost⟩ : ∃ l mid,
      LoopAbovePost aR aM cB hH kK cC inst s1 s2 src src' mid l := by
    cases going with
    | false =>
      obtain ⟨h1, h2⟩ := hloopr.1 rfl
      dsimp only at h1 h2
      subst h1 h2
      exact ⟨[], src', { run := .nil _, feeds := .nil _, src_end := Or.inl rfl }⟩
    | true => exact hloopr.2 rfl hgo
  obtain ⟨ls, hls, hks⟩ := settle_loop_run aR aM cB hH kK cC
    (StepAbove aR aM cB hH kK cC) (fun d => { now := 0#u64, cmd := .Close, did := d })
    (fun _ _ _ ha => ha) s2 false (b, s') (settle_eq aR aM cB hH kK cC s2 ▸ hset)
  let l := (0, { now := t, cmd := Command.Close, did := false }, s1) :: (lr ++ ls)
  have hrun : Run (StepAbove aR aM cB hH kK cC) s l s' := .cons htime (hpost.run.append hls)
  let d0 : Nat × AbovePay B H × Http1 B H K C HEAD LINES PENDING USER WIRE :=
    (0, { now := t, cmd := .Close, did := false }, s)
  obtain ⟨hsteps, hlast⟩ := hrun.steps d0
  have hnil : ls.filter (fun e => e.1 = 3) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp [hks e he]
  have htk : takenAbove l = takenAbove lr := by
    simp only [l, takenAbove, List.filter_cons, List.filter_append, hnil]
    simp
  have hitems : ((List.range l.length).filter fun i => (nth d0 l i).1 = 3).map
      (fun i => (nth d0 l i).2.1.cmd) = takenAbove lr := by
    rw [← htk]
    exact range_filter_map d0 (fun e => decide (e.1 = 3)) (fun e => e.2.1.cmd) l
  obtain ⟨ss, hseq⟩ := hpost.feeds.fn
  exact ⟨{
    len := l.length
    st := stOf s l
    kind := fun i => (nth d0 l i).1
    now := fun i => (nth d0 l i).2.1.now
    cmd := fun i => (nth d0 l i).2.1.cmd
    did := fun i => (nth d0 l i).2.1.did
    items := takenAbove lr
    ss := ss
  }, {
    pos := by simp [l]
    st0 := rfl
    stL := hlast
    kind0 := rfl
    now0 := rfl
    steps := fun i hi => hsteps i hi
    items_eq := hitems
    ss0 := hseq.start
    feeds := hseq.step
    src_end := by dsimp only; rw [hseq.finish]; exact hpost.src_end
  }⟩

theorem entry_above_post
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (J : Type)
    (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H)))
    (src src' : J) (w : Option fictionet_core.Time)
    (h : Http1.Insts.Fictionet_codecMachineSMDownCommand.step aR aM cB hH kK cC inst s t src
      = ok (w, s', src')) :
    ∃ d : EntryAboveData B H K C J HEAD LINES PENDING USER WIRE,
      EntryAbovePost aR aM cB hH kK cC inst s s' t src src' d := by
  cases (step_above_iff aR aM cB hH kK cC inst s s' t src src' w).mp h with
  | progressed s1 s2 _ _ _ htime hgo hloop hset _ _ =>
    exact entry_above_build aR aM cB hH kK cC inst htime hgo hloop hset
  | idle s1 s2 _ htime hgo hloop hset _ =>
    exact entry_above_build aR aM cB hH kK cC inst htime hgo hloop hset

end Http1EngineLengthBody
