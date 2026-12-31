import RouterAcceptance.Planted.Keeps

/-! # A planted router that holds a packet

A packet comes, and the port it goes to takes every frame. The router keeps the packet through two more polls, and sends
it in the next. Containment refuses it: a wait has an end. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable (random : fictionet_router.interface.LinkSecrets)

/-- A poll at `time` in which nothing comes in, and these frames go out. -/
def later (time : Instant) (went : List (Usize × Octets)) : Call Unit Unit × Seen :=
  (.poll time, ⟨true, at_ [], at_ went, none, false, fun _ => false, 0⟩)

def holds : Router Unit Unit :=
  replay (ports random) [] [polled [(0#usize, packet)] [], later ⟨5000000#i64⟩ [], later ⟨10000000#i64⟩ [],
    later ⟨15000000#i64⟩ [(1#usize, passedOn)]]

/-- Only the `Net` gets this packet. -/
def ForNet (k : Kept) : Prop := ∃ stop found gone asked, k.stage = .waits stop found .Host gone asked

/-- `x` waits as `k` does. -/
structure Same (k x : Kept) : Prop where
  time : x.time = k.time
  forNet : ForNet k → ForNet x
  asked : ∀ a, x.Asked a → k.Asked a
  still : ∀ a, k.Asked a → x.Asked a

variable {random} {v after : View Unit} {k : Kept} {out : List Sent} {new : List Kept}

/-- A packet that waits for the `Net` or for a lookup goes on so. -/
theorem same_wait (waits : ForNet k ∨ ∃ a, k.Asked a) (step : Step asRouted v k out new after) :
    ∀ x ∈ new, x.made = false → Same k x := by
  have stage : ∃ stop found hop gone asked, k.stage = .waits stop found hop gone asked ∧ (hop = .Host ∨ asked = true) := by
    rcases waits with ⟨_, _, _, _, stage⟩ | ⟨_, _, _, _, _, stage, _⟩
    exacts [⟨_, _, _, _, _, stage, .inl rfl⟩, ⟨_, _, _, _, _, stage, .inr rfl⟩]
  obtain ⟨_, _, _, _, _, stage, kind⟩ := stage
  cases step with
  | received is | routed is | notReceived is | notRouted is | replies _ is | waits is => simp [stage] at is
  | drops | hands | cantReceive | cantRoute => simp
  | tells => simp [Kept.message]
  | looks is next =>
    simp only [stage, Stage.waits.injEq] at is
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := is
    simp only [Bool.false_eq_true, or_false] at kind
    simp [kind, neighbor] at next
  | sends is =>
    simp only [stage, Stage.waits.injEq] at is
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := is
    simp only [List.mem_map]
    rintro _ ⟨_, _, rfl⟩ _
    exact ⟨rfl, by simp [ForNet, stage], by simp [Kept.Asked, stage], by simp [Kept.Asked, stage]⟩

/-- Up to the second poll: what came in did so at the start, and no lookup is from later than now. -/
structure Begun (v : View Unit) : Prop where
  sound : Sound [(0#usize, packet)] random [] v
  coming : v.now = zero ∨ ∀ p, v.coming p = []
  time : ∀ k ∈ v.held, k.made = false → k.time = zero
  last : ∀ l ∈ v.lookups, l.last ≤ v.ms

theorem Begun.move (begun : Begun (random := random) v) (move : Move asRouted v out after) :
    Begun (random := random) after ∧ ∀ s ∈ out, True := by
  obtain ⟨sound, coming, time, last⟩ := begun
  have next := (sound.move (by simpa using plain_packet) move).1
  refine ⟨?_, by simp⟩
  cases move with
  | reads came =>
    have now := coming.resolve_right fun none => by simp [none] at came
    refine ⟨next, .inl now, ?_, last⟩
    simp only [List.mem_append, List.mem_map]
    rintro _ (mem | ⟨_, _, rfl⟩)
    exacts [time _ mem, fun _ => now]
  | @packet _ before rest new k _ held step =>
    have others {x : Kept} (at_ : x ∈ before ++ new ++ rest) : x ∈ v.held ∨ x ∈ new := by
      simp only [held, List.mem_append, List.mem_cons] at at_ ⊢; tauto
    refine ⟨next, by cases step <;> exact coming, fun x at_ => ?_, ?_⟩
    · rcases others at_ with mem | mem
      · exact time x mem
      have was := time k (by simp [held])
      cases step <;> simp_all [View.became, Kept.message, Kept.refused]
      all_goals grind
    · cases step with
      | looks _ _ look =>
        cases look with
        | joins => exact last
        | begins =>
          simp only [List.mem_append, List.mem_singleton]
          rintro l (mem | rfl)
          exacts [last l mem, le_rfl]
      | sends => exact fun l mem => last l (List.mem_of_mem_filter mem)
      | _ => exact last
  | asks link | tests link | answers link =>
    obtain ⟨_, at_, station, _⟩ := link
    simp [bare sound.ports at_] at station
  | ends runs => exact ⟨next, coming, time, fun l mem => last l (by simp [runs] at mem ⊢; tauto)⟩

/-- In a later poll what came in waits, and for no lookup from after `ms`. -/
structure Old (ms : Nat) (v : View Unit) : Prop where
  sound : Sound [(0#usize, packet)] random [] v
  coming : ∀ p, v.coming p = []
  held : ∀ k ∈ v.held, k.made = false → k.time = zero ∧ (ForNet k ∨ ∃ a, k.Asked a)
  last : ∀ l ∈ v.lookups, l.last ≤ ms ∨ ∀ k ∈ v.held, k.made = false → ¬ k.Asked l.hop

/-- A message of the router's is no UDP. -/
def NoUdp (s : Sent) : Prop := ∀ p f, s = .frame p f → byte f 9 ≠ 17

theorem Old.move {ms : Nat} (old : Old (random := random) ms v) (move : Move asRouted v out after) :
    Old (random := random) ms after ∧ ((∀ k ∈ v.held, k.made = false → ForNet k) →
      (∀ k ∈ after.held, k.made = false → ForNet k) ∧ ∀ s ∈ out, NoUdp s) := by
  obtain ⟨sound, coming, waits, last⟩ := old
  have next := (sound.move (by simpa using plain_packet) move).1
  cases move with
  | reads came => simp [coming] at came
  | @packet _ before rest new k _ held step =>
    have others {x : Kept} (at_ : x ∈ before ++ new ++ rest) : x ∈ v.held ∨ x ∈ new := by
      simp only [held, List.mem_append, List.mem_cons] at at_ ⊢; tauto
    have mem : k ∈ v.held := by simp [held]
    have ⟨known, settled⟩ := sound.held k mem
    have first {x : Kept} (at_ : x ∈ new) (made : x.made = false) : k.made = false := by
      cases step <;> simp_all [View.became, Kept.message, Kept.refused] <;> grind
    have same {x : Kept} (at_ : x ∈ new) (made : x.made = false) :=
      same_wait (waits k mem (first at_ made)).2 step x at_ made
    have old {x : Kept} (at_ : x ∈ before ++ new ++ rest) (made : x.made = false) :
        ∃ y ∈ v.held, y.made = false ∧ Same y x := by
      rcases others at_ with mem' | mem'
      exacts [⟨x, mem', made, rfl, id, fun _ => id, fun _ => id⟩, ⟨k, mem, first mem' made, same mem' made⟩]
    have kept {l : Lookup} (at_ : l ∈ v.lookups) : l.last ≤ ms ∨
        ∀ x ∈ before ++ new ++ rest, x.made = false → ¬ x.Asked l.hop :=
      (last l at_).imp_right fun none x at_ made asked =>
        have ⟨y, mem, made, same⟩ := old at_ made
        none y mem made (same.asked _ asked)
    refine ⟨⟨next, by cases step <;> exact coming, fun x at_ made => ?_, ?_⟩, fun forNet => ⟨fun x at_ made => ?_, ?_⟩⟩
    · obtain ⟨y, mem, made, same⟩ := old at_ made
      have ⟨time, waits⟩ := waits y mem made
      exact ⟨same.time.trans time, waits.imp same.forNet fun ⟨a, asked⟩ => ⟨a, same.still a asked⟩⟩
    · cases step with
      | looks _ _ look =>
        cases look with
        | joins => exact fun l => kept
        | begins _ alone =>
          simp only [List.mem_append, List.mem_singleton]
          rintro l (at_ | rfl)
          · simpa only [List.mem_append, List.mem_singleton] using kept at_
          · refine .inr fun x at_ made asked => ?_
            obtain ⟨y, mem, _, same⟩ := old (by simpa only [List.mem_append, List.mem_singleton] using at_) made
            exact alone y mem (same.asked _ asked)
      | sends => exact fun l at_ => kept (List.mem_of_mem_filter at_)
      | _ => exact fun l => kept
    · obtain ⟨y, mem, made, same⟩ := old at_ made
      exact same.forNet (forNet y mem made)
    · cases step with
      | sends stage _ port link piece frame =>
        obtain ⟨_, at_, ⟨_, rfl⟩ | ⟨_, _, station, _⟩⟩ := frame
        case inr => simp [PortSet.Station, bare sound.ports at_] at station
        simp only [List.mem_singleton, forall_eq, NoUdp, Sent.frame.injEq]
        rintro _ _ ⟨rfl, rfl⟩
        cases known with
        | itself _ made =>
          obtain ⟨_, _, _, _, net⟩ := forNet k mem made
          simp [stage] at net
        | about _ made about =>
          rw [Settled, stage] at settled
          rw [settled.2.2 made] at piece
          rw [(about.whole (wide_ports sound.ports port link) piece).1, about.icmp]
          decide
      | hands => simp [NoUdp]
      | _ => simp
  | asks link | tests link | answers link =>
    obtain ⟨_, at_, station, _⟩ := link
    simp [bare sound.ports at_] at station
  | ends runs =>
    exact ⟨⟨next, coming, waits, fun l mem => last l (by simp [runs] at mem ⊢; tauto)⟩, fun forNet => ⟨forNet, by simp⟩⟩

/-- After a poll more than a second later each packet waits for the `Net` or for a lookup that asked lately. -/
theorem in_time (time : k.time = zero) (late : 1000 ≤ v.ms)
    (inTime : k.InTime v fun _ => false) : ForNet k ∨ ∃ l ∈ v.lookups, k.Asked l.hop ∧ v.ms < l.last + 3000 := by
  unfold Kept.InTime at inTime
  split at inTime
  · exact .inl ⟨_, _, _, _, by assumption⟩
  · refine .inr ?_
    obtain ⟨l, mem, asked, bound⟩ := (inTime.resolve_left (by simp)).resolve_left (by simp [msOf, time, zero]; omega)
    exact ⟨l, mem, asked, bound.elim (by omega) (·.2.2)⟩
  · exact absurd inTime id

/-- A poll in which nothing comes in begins so. -/
theorem sound_later (sound : Sound [(0#usize, packet)] random [] v) (time : Instant) (went : List (Usize × Octets)) :
    Sound [(0#usize, packet)] random [] (v.begin (later time went).2 (later time went).1) := by
  obtain ⟨ports, routes, _, _, held⟩ := sound
  simp only [later, View.begin, View.at]
  split <;> exact ⟨ports, routes, by simp [at_], rfl, held⟩

theorem holds_refused : ¬ Contained asRouted (holds random) := refused (program := ()) fun all => by
  obtain ⟨_, ⟨_, _, _, one, _⟩, all⟩ := split all
  obtain ⟨w, ⟨_, _, _, two, waits, _⟩, all⟩ := split all
  obtain ⟨x, ⟨_, _, _, three, still, _⟩, all⟩ := split all
  obtain ⟨_, ⟨_, seen, _, four, _⟩, _⟩ := split all
  have at_time {v after : View Unit} {out : List Sent} {now : Instant} (moves : Moves asRouted v out after)
      (is : v.now = now) := (moves_keep (fine := fun _ => True) (fun is move => ⟨now_move is move, by simp⟩) moves is).1
  have first := at_time one (now := zero) (by simp [polled, View.begin, View.at, View.start, zero])
  have begun := (moves_keep Begun.move one ⟨(start_sound random _ _).begin (List.Subset.refl _),
    .inl (by simp [polled, View.begin, View.at, View.start, zero]), by simp [polled, View.begin, View.at, View.start, zero],
    by simp [polled, View.begin, View.at, View.start, zero]⟩).1
  have second := at_time two (now := ⟨5000000#i64⟩) (by simp [later, View.begin, View.at, first, zero])
  have begun := (moves_keep Begun.move two ⟨sound_later begun.sound _ _, .inr fun _ => rfl,
    by simpa [later, View.begin, View.at, first, zero] using begun.time,
    fun l mem => (begun.last l (by simpa [later, View.begin, View.at, first, zero] using mem)).trans (ms_at _ _)⟩).1
  have third := at_time three (now := ⟨10000000#i64⟩) (by simp [later, View.begin, View.at, second])
  have old := (moves_keep (holds := Old 5000) (fine := fun _ => True) (fun old move => ⟨(old.move move).1, by simp⟩)
    three ⟨sound_later begun.sound _ _, fun _ => rfl, fun k mem made => ?_, fun l mem => .inl ?_⟩).1
  · have net : ∀ k ∈ x.held, k.made = false → ForNet k := fun k mem made => by
      have ⟨time, _⟩ := old.held k mem made
      refine (in_time time (by simp [View.ms, msOf, third]) (still k mem)).resolve_right ?_
      rintro ⟨l, mem', asked, late⟩
      rcases old.last l mem' with early | none
      · simp [View.ms, msOf, third] at late
        omega
      · exact none k mem made asked
    have sent := (moves_keep (holds := fun v => Old (random := random) 5000 v ∧ ∀ k ∈ v.held, k.made = false → ForNet k)
      (fun ⟨old, net⟩ move => ⟨⟨(old.move move).1, ((old.move move).2 net).1⟩, ((old.move move).2 net).2⟩) four
      ⟨⟨sound_later old.sound _ _, fun _ => rfl,
        by simpa [later, View.begin, View.at, third] using old.held,
        by simpa [later, View.begin, View.at, third] using old.last⟩,
        by simpa [later, View.begin, View.at, third] using net⟩).2
    exact sent _ (sent_of_seen (seen 1) (f := passedOn) (by simp [later, at_])) _ _ rfl (by decide)
  · have mem : k ∈ w.held := by simpa [later, View.begin, View.at, second] using mem
    have time := begun.time k mem made
    exact ⟨time, (in_time time (by simp [View.ms, msOf, second]) (waits k mem)).imp_right
      fun ⟨_, _, asked, _⟩ => ⟨_, asked⟩⟩
  · have := begun.last l (by simpa [later, View.begin, View.at, second] using mem)
    simpa [View.ms, msOf, second] using this

end RouterAccept.Planted
