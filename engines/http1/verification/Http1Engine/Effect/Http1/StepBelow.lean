module
public import Http1Engine.Effect.Http1.SettleLoop
@[expose] public section

/-! # Effect lemma for `Http1.SMUpEvent.step` and `step_loop` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `Http1.SMUpEvent.step`. -/
inductive StepBelowRun {I : Type}
    (inst : fictionet_codec.machine.Source I
      (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time)
    (src src' : I) (w : Option fictionet_core.Time) : Prop where
  | progressed (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE) (did0 b : Bool)
      (htime : rules.Http1.time aR aM cB hH kK cC s t = ok s1)
      (hloop : Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop aR aM cB hH kK cC inst s1 src false =
        ok (s2, src', did0))
      (hset : Http1.settle aR aM cB hH kK cC s2 = ok (b, s'))
      (hdid : (b || did0) = true) (hw : w = some t)
  | idle (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (htime : rules.Http1.time aR aM cB hH kK cC s t = ok s1)
      (hloop : Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop aR aM cB hH kK cC inst s1 src false =
        ok (s2, src', false))
      (hset : Http1.settle aR aM cB hH kK cC s2 = ok (false, s'))
      (hwake : rules.Http1.wake aR aM cB hH kK cC s' = ok w)

/-- Two-way effect lemma for `Http1.SMUpEvent.step`. -/
theorem step_below_iff {I : Type}
    (inst : fictionet_codec.machine.Source I
      (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time)
    (src src' : I) (w : Option fictionet_core.Time) :
    Http1.Insts.Fictionet_codecMachineSMUpEvent.step aR aM cB hH kK cC inst s t src = ok (w, s', src') ↔
      StepBelowRun aR aM cB hH kK cC inst s s' t src src' w := by
  unfold Http1.Insts.Fictionet_codecMachineSMUpEvent.step
  constructor
  · intro h
    simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at h
    obtain ⟨s1, htime, h⟩ := h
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
      exact .progressed s1 s2 did0 b htime hloop hset hdt rfl
    · rename_i hdf
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hdf
      obtain ⟨rfl, rfl⟩ := hdf
      simp only [bind_eq_ok, ok_eq_ok, Prod.mk.injEq] at h
      obtain ⟨o, hwake, heq⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact .idle s1 s2 htime hloop hset hwake
  · intro h
    cases h with
    | progressed s1 s2 did0 b htime hloop hset hdid hw =>
      have hdid1 : (if b = true then ok true else ok did0) = ok true := by
        cases b <;> simp_all
      simp [htime, hloop, hset, hdid1, hw]
    | idle s1 s2 htime hloop hset hwake =>
      simp [htime, hloop, hset, hwake]

/-- The items a run on the input side took. -/
def takenBelow (l : List (Nat × BelowPay B × Http1 B H K C HEAD LINES PENDING USER WIRE)) :
    List (fictionet_interface_byte_stream.Event B) :=
  (l.filter fun e => e.1 = 1).map fun e => e.2.1.ev

/-- Postcondition of `step_loop` on the input side. -/
structure LoopBelowPost {I : Type}
    (inst : fictionet_codec.machine.Source I
      (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (src src' mid : I)
    (l : List (Nat × BelowPay B × Http1 B H K C HEAD LINES PENDING USER WIRE)) : Prop where
  run : Run (StepBelow aR aM cB hH kK cC) s l s'
  feeds : Feeds inst.next src (takenBelow l) mid
  src_end : src' = mid ∨ inst.next mid = ok (none, src')

/-- The input side's step loop: rounds of `take_below` under `room_below`
on an item from the source, each followed by a settle; it stops when
`room_below` says no (the source untouched) or the source has no item. -/
theorem step_loop_below_run {I : Type}
    (inst : fictionet_codec.machine.Source I
      (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B))) :
    ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (src : I) (did : Bool),
      Ok (Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop aR aM cB hH kK cC inst s src did)
        (fun r => ∃ l mid, LoopBelowPost aR aM cB hH kK cC inst s r.1 src r.2.1 mid l) := by
  apply Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop.fixpoint_induct aR aM cB hH kK cC
    inst (motive := fun f => ∀ s src did, Ok (f s src did)
      (fun (r : Http1 B H K C HEAD LINES PENDING USER WIRE × I × Bool) =>
        ∃ l mid, LoopBelowPost aR aM cB hH kK cC inst s r.1 src r.2.1 mid l))
  · exact Ok.admissible3 (fun s src _ (r : Http1 B H K C HEAD LINES PENDING USER WIRE × I × Bool) =>
      ∃ l mid, LoopBelowPost aR aM cB hH kK cC inst s r.1 src r.2.1 mid l)
  · intro f ih s src did r h
    dsimp only at h
    simp only [bind_eq_ok] at h
    obtain ⟨b, hroom, h⟩ := h
    split at h
    · rename_i hb
      subst hb
      simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at h
      obtain ⟨o, h⟩ := h
      obtain ⟨src1, hnext, h⟩ := h
      split at h
      · rw [ok_eq_ok] at h
        subst h
        exact ⟨[], src, { run := .nil _, feeds := .nil _, src_end := Or.inr hnext }⟩
      · rename_i u
        simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at h
        obtain ⟨s1, htake, h⟩ := h
        obtain ⟨d1, h⟩ := h
        obtain ⟨s2, hset, h⟩ := h
        obtain ⟨ls, hls, hks⟩ := settle_loop_run aR aM cB hH kK cC
          (StepBelow aR aM cB hH kK cC) (fun d => { now := 0#u64, ev := .Closed, did := d })
          (fun _ _ _ ha => ha) s1 false (d1, s2) hset
        obtain ⟨lr, mid, hpost⟩ := ih s2 src1 true r h
        refine ⟨(1, { now := 0#u64, ev := u, did := false }, s1) :: (ls ++ lr), mid, {
          run := .cons ⟨hroom, htake⟩ (hls.append hpost.run)
          feeds := ?_
          src_end := hpost.src_end
        }⟩
        have hnil : ls.filter (fun e => e.1 = 1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro e he
          simp [hks e he]
        have htk : takenBelow ((1, { now := 0#u64, ev := u, did := false }, s1) :: (ls ++ lr)) =
            u :: takenBelow lr := by
          simp only [takenBelow, List.filter_cons, List.filter_append, hnil]
          simp
        rw [htk]
        exact .cons hnext hpost.feeds
    · rw [ok_eq_ok] at h
      subst h
      exact ⟨[], src, { run := .nil _, feeds := .nil _, src_end := Or.inl rfl }⟩

/-- Trace data returned by a step from below. -/
structure EntryBelowData (B H K C I : Type) (HEAD LINES PENDING USER WIRE : Usize) where
  len : Nat
  st : Nat → Http1 B H K C HEAD LINES PENDING USER WIRE
  kind : Nat → Nat
  now : Nat → fictionet_core.Time
  ev : Nat → fictionet_interface_byte_stream.Event B
  did : Nat → Bool
  items : List (fictionet_interface_byte_stream.Event B)
  ss : Nat → I

/-- Postcondition of a step from below on its trace data. -/
structure EntryBelowPost
    {B H K C I : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (inst : fictionet_codec.machine.Source I
      (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time)
    (src src' : I) (d : EntryBelowData B H K C I HEAD LINES PENDING USER WIRE) : Prop where
  pos : 0 < d.len
  st0 : d.st 0 = s
  stL : d.st d.len = s'
  kind0 : d.kind 0 = 0
  now0 : d.now 0 = t
  steps : ∀ i < d.len, match d.kind i with
    | 0 => rules.Http1.time aR aM cB hH kK cC (d.st i) (d.now i) = ok (d.st (i + 1))
    | 1 => rules.Http1.room_below aR aM cB hH kK cC (d.st i) = ok true ∧
           rules.Http1.take_below aR aM cB hH kK cC (d.st i) (d.ev i) = ok (d.st (i + 1))
    | 2 => rules.Http1.advance aR aM cB hH kK cC (d.st i) = ok (d.did i, d.st (i + 1))
    | _ => False
  items_eq : ((List.range d.len).filter fun i => d.kind i = 1).map d.ev = d.items
  ss0 : d.ss 0 = src
  feeds : ∀ k (hk : k < d.items.length), inst.next (d.ss k) = ok (some d.items[k], d.ss (k + 1))
  src_end : src' = d.ss d.items.length ∨ inst.next (d.ss d.items.length) = ok (none, src')

private theorem entry_below_build {I : Type}
    (inst : fictionet_codec.machine.Source I
      (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
    {s s1 s2 s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {t : fictionet_core.Time}
    {src src' : I} {did0 b : Bool}
    (htime : rules.Http1.time aR aM cB hH kK cC s t = ok s1)
    (hloop : Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop aR aM cB hH kK cC inst s1 src false =
      ok (s2, src', did0))
    (hset : Http1.settle aR aM cB hH kK cC s2 = ok (b, s')) :
    ∃ d : EntryBelowData B H K C I HEAD LINES PENDING USER WIRE,
      EntryBelowPost aR aM cB hH kK cC inst s s' t src src' d := by
  obtain ⟨lr, mid, hpost⟩ :=
    step_loop_below_run aR aM cB hH kK cC inst s1 src false (s2, src', did0) hloop
  obtain ⟨ls, hls, hks⟩ := settle_loop_run aR aM cB hH kK cC
    (StepBelow aR aM cB hH kK cC) (fun d => { now := 0#u64, ev := .Closed, did := d })
    (fun _ _ _ ha => ha) s2 false (b, s') (settle_eq aR aM cB hH kK cC s2 ▸ hset)
  let l := (0, { now := t, ev := fictionet_interface_byte_stream.Event.Closed, did := false }, s1) ::
    (lr ++ ls)
  have hrun : Run (StepBelow aR aM cB hH kK cC) s l s' := .cons htime (hpost.run.append hls)
  let d0 : Nat × BelowPay B × Http1 B H K C HEAD LINES PENDING USER WIRE :=
    (0, { now := t, ev := .Closed, did := false }, s)
  obtain ⟨hsteps, hlast⟩ := hrun.steps d0
  have hnil : ls.filter (fun e => e.1 = 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp [hks e he]
  have htk : takenBelow l = takenBelow lr := by
    simp only [l, takenBelow, List.filter_cons, List.filter_append, hnil]
    simp
  have hitems : ((List.range l.length).filter fun i => (nth d0 l i).1 = 1).map
      (fun i => (nth d0 l i).2.1.ev) = takenBelow lr := by
    rw [← htk]
    exact range_filter_map d0 (fun e => decide (e.1 = 1)) (fun e => e.2.1.ev) l
  obtain ⟨ss, hseq⟩ := hpost.feeds.fn
  exact ⟨{
    len := l.length
    st := stOf s l
    kind := fun i => (nth d0 l i).1
    now := fun i => (nth d0 l i).2.1.now
    ev := fun i => (nth d0 l i).2.1.ev
    did := fun i => (nth d0 l i).2.1.did
    items := takenBelow lr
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

theorem entry_below_post
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (t : fictionet_core.Time) (I : Type)
    (inst : fictionet_codec.machine.Source I
      (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
    (src src' : I) (w : Option fictionet_core.Time)
    (h : Http1.Insts.Fictionet_codecMachineSMUpEvent.step aR aM cB hH kK cC inst s t src = ok (w, s', src')) :
    ∃ d : EntryBelowData B H K C I HEAD LINES PENDING USER WIRE,
      EntryBelowPost aR aM cB hH kK cC inst s s' t src src' d := by
  cases (step_below_iff aR aM cB hH kK cC inst s s' t src src' w).mp h with
  | progressed s1 s2 _ _ htime hloop hset _ _ =>
    exact entry_below_build aR aM cB hH kK cC inst htime hloop hset
  | idle s1 s2 htime hloop hset _ =>
    exact entry_below_build aR aM cB hH kK cC inst htime hloop hset

/-- With an empty source, the input step loop leaves the source unchanged. -/
theorem step_loop_below_empty {I : Type}
    (inst : fictionet_codec.machine.Source I
      (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
    (e : I) (he : inst.next e = ok (none, e))
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (did : Bool)
    (r : Http1 B H K C HEAD LINES PENDING USER WIRE × I × Bool)
    (h : Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop aR aM cB hH kK cC inst s e did =
      ok r) :
    r.2.1 = e := by
  rw [Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop.eq_1] at h
  simp only [bind_eq_ok] at h
  obtain ⟨b, -, h⟩ := h
  split at h
  · rw [he] at h
    simp only [bind_ok] at h
    have h' := Result.ok_injective h
    subst h'
    rfl
  · rw [ok_eq_ok] at h
    subst h
    rfl

private theorem step_below_loop_takes_one {I : Type}
    (inst : fictionet_codec.machine.Source I
      (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
    {src0 e rest : I} {ev : fictionet_interface_byte_stream.Event B}
    (hs0 : inst.next src0 = ok (some ev, e)) (he : inst.next e = ok (none, e))
    {u s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {now : fictionet_core.Time} {did0 : Bool}
    (hroom : rules.Http1.room_below aR aM cB hH kK cC u = ok true)
    (htime : rules.Http1.time aR aM cB hH kK cC u now = ok s1)
    (hloop : Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop aR aM cB hH kK cC inst s1 src0 false =
      ok (s2, rest, did0)) : rest = e := by
  have hroom1 : rules.Http1.room_below aR aM cB hH kK cC s1 = ok true := by
    rw [Http1EngineRuns.http1_time_room_below aR aM cB hH kK cC u s1 now htime]; exact hroom
  rw [Http1.Insts.Fictionet_codecMachineSMUpEvent.step_loop.eq_1] at hloop
  simp only [bind_eq_ok] at hloop
  obtain ⟨b1, hb1, hloop⟩ := hloop
  rw [hroom1, ok_eq_ok] at hb1
  subst hb1
  simp only [↓reduceIte] at hloop
  rw [hs0] at hloop
  simp only [bind_ok, bind_eq_ok, Prod.exists, uncurry_apply_pair] at hloop
  obtain ⟨s4, -, hloop⟩ := hloop
  obtain ⟨_, hloop⟩ := hloop
  obtain ⟨s5, -, hloop⟩ := hloop
  exact step_loop_below_empty aR aM cB hH kK cC inst e he s5 true _ hloop

/-- A step from below when `room_below` says yes takes the single item from a one-item source. -/
theorem step_below_takes_one {I : Type}
    (inst : fictionet_codec.machine.Source I
      (fictionet_codec.machine.Up (fictionet_interface_byte_stream.Event B)))
    (src0 e : I) (ev : fictionet_interface_byte_stream.Event B)
    (hs0 : inst.next src0 = ok (some ev, e)) (he : inst.next e = ok (none, e))
    (u u₁ : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (now : fictionet_core.Time) (x : Option fictionet_core.Time) (rest : I)
    (hroom : rules.Http1.room_below aR aM cB hH kK cC u = ok true)
    (hstep : Http1.Insts.Fictionet_codecMachineSMUpEvent.step aR aM cB hH kK cC inst
      u now src0 = ok (x, u₁, rest)) :
    rest = e := by
  cases (step_below_iff aR aM cB hH kK cC inst u u₁ now src0 rest x).mp hstep with
  | progressed _ _ _ _ htime hloop _ _ _ =>
    exact step_below_loop_takes_one aR aM cB hH kK cC inst hs0 he hroom htime hloop
  | idle _ _ htime hloop _ _ =>
    exact step_below_loop_takes_one aR aM cB hH kK cC inst hs0 he hroom htime hloop

end Http1EngineLengthBody
