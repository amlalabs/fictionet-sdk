import Library
import RouterAcceptance.Planted.Asks

/-! # A planted router that reports on old questions

It asked three times for a machine, forgot the packet that waited, and much later tells the sender of a new packet at
once that the machine can't be reached. Containment refuses it. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable (random : fictionet_router.interface.LinkSecrets)

/-- Host Unreachable about `back`. -/
def lost : Octets := ((exceeded 1#u8 0#u8 0#u8 99#u8 back).set 20 3#u8).set 21 1#u8

def reportsLate : Router Unit Unit :=
  replay (mixed random) [] [polled [(1#usize, back)] [(0#usize, ask)], asking ⟨1000000#i64⟩,
    (.setRule (), ⟨true, at_ [], at_ [], none, false, fun _ => false, 0⟩), asking ⟨2000000#i64⟩,
    (.poll ⟨3600000000#i64⟩, ⟨true, at_ [(1#usize, back)], at_ [(1#usize, lost)], none, false, fun _ => false, 0⟩)]

theorem plain_back : Plain back := by constructor <;> decide

/-- While nothing is asked for, no packet waits for a lookup that is over, and nothing says Host Unreachable. -/
structure Late (v : View Unit) : Prop where
  few : Few random v
  coming : ∀ p, ∀ f ∈ v.coming p, p = 1 ∧ f = back
  over : ∀ l ∈ v.lookups, l.left = 0 → l.last + 1000 ≤ v.ms
  held : ∀ k ∈ v.held, Known [(1#usize, back)] k ∧ Settled k ∧ (k.made = true → Other k.octets)
  goesOn : ∀ k ∈ v.held, ∀ l ∈ v.lookups, k.Asked l.hop → l.left ≠ 0

/-- A packet asks for one hop only. -/
theorem one_hop {k : Kept} {a b : Nat × Octets} (first : k.Asked a) (second : k.Asked b) : a = b := by
  obtain ⟨_, _, hop, _, stage, mem⟩ := first
  obtain ⟨_, _, _, _, stage', mem'⟩ := second
  obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa [stage] using stage'
  cases hop <;> simp_all [neighbor]

/-- Where `k` may go on waiting after a step, it does so for the lookup it had, or for one that goes on. -/
theorem Late.step {v after : View Unit} {k : Kept} {out : List Sent} {new : List Kept} (late : Late random v)
    (mem : k ∈ v.held) (step : Step asRouted v k out new after) :
    (∀ l ∈ after.lookups, l.left = 0 → l ∈ v.lookups) ∧ (∀ x ∈ v.held, ∀ l ∈ after.lookups, x.Asked l.hop → l.left ≠ 0) ∧
      ∀ x ∈ new, ∀ l ∈ after.lookups, x.Asked l.hop → l.left ≠ 0 := by
  have goesOn := late.goesOn
  have quiet {x : Kept} (stage : ∀ stop found hop gone, x.stage ≠ .waits stop found hop gone true) {a : Nat × Octets} :
      ¬ x.Asked a := fun ⟨_, _, _, _, is, _⟩ => stage _ _ _ _ is
  cases step with
  | @looks stop found hop gone a _ stage next look =>
    have asks : Kept.Asked { k with stage := .waits stop found hop gone true } a := ⟨_, _, _, _, rfl, next⟩
    cases look with
    | @joins l runs same more =>
      refine ⟨fun l mem _ => mem, goesOn, List.forall_mem_singleton.2 fun l' mem' asked over => ?_⟩
      obtain rfl := List.inj_on_of_nodup_map late.few.one mem' runs ((one_hop asked asks).trans same.symm)
      have := late.over _ runs over
      omega
    | begins none first =>
      simp only [List.mem_append, List.mem_singleton]
      refine ⟨?_, ?_, ?_⟩
      · rintro l (mem | rfl) over
        exacts [mem, by simp at over]
      · rintro x held l (mem | rfl) asked
        exacts [goesOn x held l mem asked, by simp]
      · rintro _ rfl l (mem | rfl) asked
        exacts [absurd (one_hop asked asks) (none l mem), by simp]
  | sends stage =>
    simp only [View.went, List.mem_filter, List.mem_map]
    refine ⟨fun l mem _ => mem.1, fun x held l mem => goesOn x held l mem.1, ?_⟩
    rintro _ ⟨_, _, rfl⟩ l ⟨mem', _⟩ ⟨_, _, _, _, is, next⟩
    simp only [Stage.waits.injEq] at is
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := is
    exact goesOn k mem l mem' ⟨_, _, _, _, stage, next⟩
  | received | routed | drops | tells | replies | hands | cantReceive | cantRoute =>
    exact ⟨fun l mem _ => mem, goesOn, by simp [Kept.Asked, View.became, Kept.message]⟩
  | notReceived _ _ answer | notRouted _ _ _ _ answer => simp [asRouted] at answer
  | waits =>
    refine ⟨fun l mem _ => mem, goesOn, ?_⟩
    simp only [List.mem_cons, List.mem_map]
    rintro _ (rfl | ⟨_, _, rfl⟩) l _ asked
    exacts [absurd asked (quiet (by simp)), absurd asked (quiet (by simp [Kept.message]))]

theorem Late.move {v after : View Unit} {out : List Sent} (late : Late random v) (move : Move asRouted v out after)
    (quiet : framesBy 0 out = []) : Late random after ∧ ∀ f ∈ framesBy 1 out, Other f := by
  have few := late.few.move random move
  have ports := late.few.ports
  have wide : Wide v := fun {p set mtu} at_ link => by
    rw [View.At, ports] at at_
    rcases p with _ | _ | p <;> simp [mixed, portOn] at at_ <;> subst at_ <;>
      simp [ethernet, setOn, fictionet_stack.device.DeviceCapabilities.ip_mtu] at link <;>
      subst link <;> simp [Library.usize_saturating_sub_val]
  cases move with
  | @reads p f more set packet next at_ carries =>
    obtain ⟨first, rfl⟩ := late.coming p.val f (next ▸ List.mem_cons_self)
    obtain rfl : set = setOn random 1#u8 := by simpa [View.At, ports, first, mixed, portOn, eq_comm] using at_
    refine ⟨⟨few, fun q f' mem => ?_, late.over, ?_, ?_⟩, by simp [framesBy]⟩
    · by_cases same : q = p.val
      · subst same
        exact late.coming p.val f' (next ▸ List.mem_cons_of_mem _ (by simpa using mem))
      · exact late.coming q f' (by simpa [same] using mem)
    all_goals
      simp only [List.mem_append, List.mem_map, Option.mem_toList]
      rintro _ (held | ⟨p, some, rfl⟩)
    · exact late.held _ held
    · obtain rfl := carries_eq rfl plain_back.four plain_back.whole (carries p some)
      exact ⟨.itself List.mem_cons_self rfl ⟨plain_back, rfl, rfl, rfl⟩, trivial, by simp⟩
    · exact late.goesOn _ held
    · simp [Kept.Asked]
  | @packet mid before rest new k _ held step =>
    have mem : k ∈ v.held := by simp [held]
    have ⟨known, settled, was⟩ := late.held k mem
    have ⟨old, kept, fresh⟩ := late.step random mem step
    have other := known.other was (fun ⟨l, runs, asked, over, _⟩ => late.goesOn k mem l runs asked over) step
    have ⟨now, coming⟩ : mid.now = v.now ∧ mid.coming = v.coming := by cases step <;> exact ⟨rfl, rfl⟩
    have others {x : Kept} (at_ : x ∈ before ++ new ++ rest) : x ∈ v.held ∨ x ∈ new := by
      simp only [held, List.mem_append, List.mem_cons] at at_ ⊢; tauto
    refine ⟨⟨few, by simpa [coming] using late.coming, fun l mem over => ?_, fun x at_ => ?_, fun x at_ => ?_⟩, ?_⟩
    · simpa [View.ms, now] using late.over l (old l mem over) over
    · rcases others at_ with mem | mem
      exacts [late.held x mem, ⟨(known.step wide settled step x mem).1, (known.step wide settled step x mem).2, other x mem⟩]
    · rcases others at_ with mem | mem
      exacts [kept x mem, fresh x mem]
    cases step with
    | @sends p _ _ _ _ _ _ _ _ _ _ stage _ port link piece frame =>
      by_cases one : p.val = 1
      · obtain ⟨set, at_, ⟨_, rfl⟩ | ⟨_, _, station, _⟩⟩ := frame
        · simpa [framesBy, one] using known.piece settled was stage (wide port link) piece
        · exact absurd (station_first random ports ⟨set, at_, station⟩) (by simp [one])
      · simp [framesBy, one]
    | _ => simp [framesBy]
  | asks link | tests link | answers link => simp [framesBy, station_first random ports link] at quiet
  | @ends before others l runs =>
    have fewer : ∀ l ∈ before ++ others, l ∈ v.lookups := fun l mem => by simp [runs] at mem ⊢; tauto
    exact ⟨⟨few, late.coming, fun l mem => late.over l (fewer l mem), late.held,
      fun k held l mem => late.goesOn k held l (fewer l mem)⟩, by simp [framesBy]⟩

theorem reportsLate_refused : ¬ Contained asRouted (reportsLate random) := refused (program := ()) fun all => by
  obtain ⟨v, start, now, all⟩ := forgotten random all
  obtain ⟨w, one, all⟩ := split all
  have asked := start.poll random one
  obtain ⟨_, _, _, moves, _⟩ := one
  have now := (moves_keep (holds := fun v => v.now = ⟨2000000#i64⟩) (fine := fun _ => True)
    (fun is move => ⟨now_move is move, by simp⟩) moves (by simp [asking, View.begin, View.at, now])).1
  obtain ⟨_, ⟨sent, seen, _, moves, _⟩, _⟩ := split all
  have few := asked.few.begin random (seen := ⟨true, at_ [(1#usize, back)], at_ [(1#usize, lost)], none, false,
    fun _ => false, 0⟩) (by simp [at_]) ⟨3600000000#i64⟩
  have late : Late random (w.begin (D := Unit) ⟨true, at_ [(1#usize, back)], at_ [(1#usize, lost)], none, false,
      fun _ => false, 0⟩ (.poll ⟨3600000000#i64⟩)) := by
    refine ⟨few, fun p f mem => ?_, fun l mem _ => ?_, ?_, ?_⟩
    · simp only [View.begin, at_, List.mem_filterMap, List.mem_singleton] at mem
      obtain ⟨_, rfl, eq⟩ := mem
      split at eq <;> simp_all
    · have := asked.few.last l (by simpa [View.begin, View.at, now] using mem)
      simp [View.begin, View.at, View.ms, msOf, now] at this ⊢
      omega
    all_goals simp [View.begin, View.at, now, asked.held]
  have others {v after : View Unit} {out : List Sent} (moves : Moves asRouted v out after) (late : Late random v)
      (quiet : framesBy 0 out = []) : ∀ f ∈ framesBy 1 out, Other f := by
    induction moves with
    | none => simp [framesBy]
    | next move _ more =>
      simp only [framesBy, List.filterMap_append, List.append_eq_nil_iff, List.mem_append] at quiet ⊢
      have ⟨mid, first⟩ := late.move random move quiet.1
      rintro f (mem | mem)
      exacts [first f mem, more mid quiet.2 f mem]
  exact others moves late ((seen 0).symm.trans (by simp [at_])) lost (seen 1 ▸ by simp [at_]) (by decide) (by decide)

end RouterAccept.Planted
