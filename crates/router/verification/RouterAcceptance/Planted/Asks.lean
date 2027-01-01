import RouterAcceptance.Planted.Floods

/-! # Planted routers whose link asks wrongly

One asks for ever for the address of a machine that no packet waits for any more, one reports a machine that it only just
asked for, and one reports a machine for questions that went before the packet came. Containment refuses each. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable (random : fictionet_router.interface.LinkSecrets)

/-! ## For ever -/

/-- The router asks who has 10.0.0.9. -/
def ask : Octets :=
  ether broadcast [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] 0x0806 ++
    arp 1 [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] [10#u8, 0#u8, 0#u8, 1#u8] (Wire.beBytes 6 0) [10#u8, 0#u8, 0#u8, 9#u8] ++
    padding 42

/-- UDP from 10.0.1.9 to 10.0.0.9. -/
def back : Octets := (packet.set 14 1#u8).set 18 0#u8

/-- An Ethernet port on 10.0.0.0/24 and a bare-IP one on 10.0.1.0/24. -/
def mixed : List (NewPort Unit) := [some ((), ethernet random), portOn random 1#u8]

/-- A poll at `time` in which the router asks, and nothing comes in. -/
def asking (time : Instant) : Call Unit Unit × Seen :=
  (.poll time, ⟨true, at_ [], at_ [(0#usize, ask)], none, false, fun _ => false, 0⟩)

/-- A packet waits for 10.0.0.9 until the program sets a new rule. The router asks once a second all the same. -/
def asksForEver : Router Unit Unit :=
  replay (mixed random) [] [polled [(1#usize, back)] [(0#usize, ask)], asking ⟨1000000#u64⟩,
    (.setRule (), ⟨true, at_ [], at_ [], none, false, fun _ => false, 0⟩), asking ⟨2000000#u64⟩, asking ⟨3000000#u64⟩,
    asking ⟨4000000#u64⟩, asking ⟨5000000#u64⟩, asking ⟨6000000#u64⟩, asking ⟨7000000#u64⟩, asking ⟨8000000#u64⟩]

/-- The questions that the lookups of `a` have left. -/
def questions (lookups : List Lookup) (a : Nat × Octets) : Nat := ((lookups.filter (·.hop = a)).map (·.left)).sum

theorem questions_append (some more : List Lookup) (a : Nat × Octets) :
    questions (some ++ more) a = questions some a + questions more a := by simp [questions]

theorem questions_cons (l : Lookup) (more : List Lookup) (a : Nat × Octets) :
    questions (l :: more) a = (if l.hop = a then l.left else 0) + questions more a := by
  by_cases same : l.hop = a <;> simp [questions, same]

/-- The link of port 0 owes no answer and has no IPv6 address to test. For each address it has at most one lookup, and
at most three questions left in it and three after it. -/
structure Few (v : View Unit) : Prop where
  ports : v.ports = (mixed random).map (·.map (·.2))
  coming : v.coming 0 = []
  owed : ∀ q ∈ v.owed, q.1 ≠ 0
  untested : ∀ a ∈ v.untested, a.2.length = 4
  wanted : ∀ a, v.wanted.count a ≤ 3
  one : (v.lookups.map (·.hop)).Nodup
  lookups : ∀ a, questions v.lookups a ≤ 3
  last : ∀ l ∈ v.lookups, l.last ≤ v.ms

theorem Few.move {v after : View Unit} {out : List Sent} (few : Few random v) (move : Move asRouted v out after) :
    Few random after := by
  obtain ⟨ports, coming, owed, untested, wanted, one, lookups, last⟩ := few
  cases move with
  | @reads p f more _ _ next =>
    have other : p.val ≠ 0 := by intro first; simp [first, coming] at next
    refine ⟨ports, by simp [other.symm, coming], fun q mem => ?_, untested, wanted, one, lookups, last⟩
    rcases List.mem_append.1 mem with mem | mem
    exacts [owed q mem, List.mem_singleton.1 mem ▸ other]
  | packet _ step =>
    cases step with
    | @looks _ _ _ _ a _ _ _ look =>
      cases look with
      | joins => exact ⟨ports, coming, owed, untested, wanted, one, lookups, last⟩
      | begins none =>
        refine ⟨ports, coming, owed, untested, wanted, ?_, fun b => ?_, ?_⟩
        · simpa [List.nodup_append] using ⟨one, none⟩
        · have := lookups b
          by_cases same : a = b
          · subst same
            have free : v.lookups.filter (·.hop = a) = [] := by simpa [List.filter_eq_nil_iff] using none
            simp [questions, free]
          · simpa [questions_append, questions_cons, same, questions] using this
        · simp only [List.mem_append, List.mem_singleton]
          rintro l (mem | rfl)
          exacts [last l mem, le_rfl]
    | @sends p ip =>
      refine ⟨ports, coming, owed, untested, fun a => ?_, one.sublist (List.filter_sublist.map _), fun a => ?_,
        fun l mem => last l (List.mem_of_mem_filter mem)⟩
      · have := wanted a
        by_cases same : a = (p.val, octetsOf ip)
        · subst same
          simp [View.went, List.count_eq_zero_of_not_mem]
        · simpa [View.went, List.count_replicate, List.count_filter, same, Ne.symm same] using this
      · refine (List.Sublist.sum_le_sum ((List.filter_sublist.filter _).map _) (by simp)).trans (lookups a)
    | _ => exact ⟨ports, coming, owed, untested, wanted, one, lookups, last⟩
  | asks _ may =>
    cases may with
    | first eq =>
      refine ⟨ports, coming, owed, untested, wanted, by simpa [eq] using one, fun b => ?_, fun l mem => ?_⟩
      · have := lookups b
        simp only [eq, questions_append, questions_cons] at this ⊢
        split at this <;> simp_all
        omega
      · simp only [List.mem_append, List.mem_cons] at mem
        rcases mem with mem | rfl | mem
        exacts [last l (by simp [eq, mem]), le_rfl, last l (by simp [eq, mem])]
    | again eq =>
      refine ⟨ports, coming, owed, untested, fun b => ?_, one, lookups, last⟩
      have := wanted b
      simp only [eq, List.count_append, List.count_cons] at this ⊢
      omega
  | tests _ eq =>
    exact ⟨ports, coming, owed, fun a mem => untested a (by rw [eq]; simp at mem ⊢; tauto), wanted, one, lookups, last⟩
  | answers _ eq =>
    exact ⟨ports, coming, fun a mem => owed a (by rw [eq]; simp at mem ⊢; tauto), untested, wanted, one, lookups, last⟩
  | @ends before others l eq =>
    have fewer : (before ++ others).Sublist v.lookups := eq ▸ (List.sublist_cons_self l others).append_left before
    refine ⟨ports, coming, owed, untested, wanted, one.sublist (fewer.map _), fun b => ?_, fun l mem => last l (fewer.subset mem)⟩
    have := lookups b
    simp only [eq, questions_append, questions_cons] at this ⊢
    omega

/-- How often the router asks for 10.0.0.9. -/
def asks (sent : List Sent) : Nat :=
  sent.countP fun
    | .frame _ f => f = ask
    | .handed _ => false

/-- No packet is there, and the `n` questions that went were of the six that were left. -/
structure Left (v : View Unit) (n : Nat) : Prop where
  few : Few random v
  held : v.held = []
  coming : ∀ p, v.coming p = []
  left : v.wanted.count (0, [10#u8, 0#u8, 0#u8, 9#u8]) + questions v.lookups (0, [10#u8, 0#u8, 0#u8, 9#u8]) + n ≤ 6

/-- Only the first port has a link of its own. -/
theorem station_first {v : View Unit} (all : v.ports = (mixed random).map (·.map (·.2))) {p : Nat} {me : Octets}
    (link : v.Station p me) : p = 0 := by
  obtain ⟨_, at_, station, _⟩ := link
  rw [View.At, all] at at_
  rcases p with _ | _ | p <;> simp [mixed, portOn] at at_ <;> subst at_ <;> simp [setOn] at station ⊢

/-- `ask` asks for 10.0.0.9 and for nothing else. -/
theorem ask_for {v : View Unit} {p : Nat} {me a : Octets} (long : me.length = 6) (question : v.Question p me a ask) :
    a = [10#u8, 0#u8, 0#u8, 9#u8] := by
  generalize is : ask = f at question
  cases question with
  | arp _ four =>
    obtain ⟨_, _, _, _, rfl⟩ := list4 four.1
    obtain ⟨_, _, _, _, rfl⟩ := list4 four.2
    rw [show [10#u8, 0#u8, 0#u8, 9#u8] = part ask 38 4 by decide, is]
    simp [arp, ether, part, broadcast, Wire.beBytes, long, List.drop_append]
  | solicit _ _ dest written =>
    obtain ⟨long_a, _, mac, message, _, ⟨sum, two, rfl, _⟩, rfl⟩ := written
    have := congrArg List.length is
    rcases dest with rfl | rfl <;>
      simp [ask, arp, ether, header6, broadcast, padding, solicitedNode, Wire.beBytes, long, long_a, two] at this <;>
      omega

theorem Left.move {v after : View Unit} {out : List Sent} {n : Nat} (holds : Left random v n)
    (move : Move asRouted v out after) : Left random after (n + asks out) := by
  have few := holds.few.move random move
  obtain ⟨⟨ports, _, owed, untested, _, _, _, _⟩, held, coming, left⟩ := holds
  cases move with
  | reads next => simp [coming] at next
  | packet eq => simp [held] at eq
  | @asks _ p me a f link may _ question =>
    obtain rfl := station_first random ports link
    have is : f = ask → a = [10#u8, 0#u8, 0#u8, 9#u8] := by
      rintro rfl
      obtain ⟨_, _, _, _, _, rfl⟩ := link
      exact ask_for (by simp) question
    refine ⟨few, by cases may <;> exact held, by cases may <;> exact coming, ?_⟩
    cases may with
    | first eq | again eq =>
      simp only [eq, asks, List.countP_singleton, questions_append, questions_cons, List.count_append,
        List.count_cons] at left ⊢
      by_cases same : f = ask <;> by_cases other : a = [10#u8, 0#u8, 0#u8, 9#u8] <;> simp_all <;> omega
  | tests _ eq test =>
    obtain ⟨_, _, _, six, _⟩ := test
    simp [untested _ (eq ▸ List.mem_append_right _ List.mem_cons_self)] at six
  | answers link eq =>
    exact absurd (station_first random ports link) (owed _ (eq ▸ List.mem_append_right _ List.mem_cons_self))
  | ends eq =>
    refine ⟨few, held, coming, ?_⟩
    simp only [eq, asks, questions_append, questions_cons, List.countP_nil] at left ⊢
    omega

/-- A poll in which nothing comes in at port 0 begins so. -/
theorem Few.begin {v : View Unit} (few : Few random v) {seen : Seen} (quiet : seen.came 0 = []) (time : Instant) :
    Few random (v.begin (D := Unit) seen (.poll time)) := by
  obtain ⟨ports, _, owed, untested, wanted, one, lookups, last⟩ := few
  have last := fun l mem => (last l mem).trans (ms_at v time)
  revert last
  simp only [View.begin, View.at]
  split <;> exact fun last => ⟨ports, quiet, owed, untested, wanted, one, lookups, last⟩

theorem Left.poll {v after : View Unit} {n : Nat} {time : Instant} (holds : Left random v n)
    (one : Allows asRouted v (asking time).1 (asking time).2 after) : Left random after (n + 1) := by
  obtain ⟨sent, seen, _, moves, _⟩ := one
  have start : Left random (v.begin (asking time).2 (asking time).1) n := by
    refine ⟨holds.few.begin random rfl time, ?_, fun _ => rfl, ?_⟩ <;> simp only [asking, View.begin, View.at] <;> split
    exacts [holds.held, holds.held, holds.left, holds.left]
  have last := moves_count (count := asks) rfl (by intros; exact List.countP_append) (Left.move random) moves start
  have went : 0 < asks sent := List.countP_pos_iff.2
    ⟨_, sent_of_seen (seen 0) (f := ask) (by simp [asking, at_]), by simp⟩
  exact ⟨last.few, last.held, last.coming, by have := last.left; omega⟩

/-- Moves read no more than came in. -/
theorem empty_move {v after : View Unit} {out : List Sent} (none : ∀ p, v.coming p = [])
    (move : Move asRouted v out after) : ∀ p, after.coming p = [] := by
  cases move with
  | reads next => simp [none] at next
  | packet _ step => cases step <;> exact none
  | asks _ may => cases may <;> exact none
  | tests | answers | ends => exact none

/-- After its first two questions the link has few left, and no packet is there once the rule is new. -/
theorem forgotten {rest : List (Call Unit Unit × Seen)}
    (all : AllowsAll asRouted (.start (mixed random) [] ()) (polled [(1#usize, back)] [(0#usize, ask)] ::
      asking ⟨1000000#u64⟩ :: (.setRule (), ⟨true, at_ [], at_ [], none, false, fun _ => false, 0⟩) :: rest)) :
    ∃ v, Left random v 0 ∧ v.now = ⟨1000000#u64⟩ ∧ AllowsAll asRouted v rest := by
  obtain ⟨_, ⟨_, _, _, first, _⟩, all⟩ := split all
  obtain ⟨_, ⟨_, _, _, second, _⟩, all⟩ := split all
  obtain ⟨_, ⟨_, _, _, third, _⟩, all⟩ := split all
  have keeps {v after : View Unit} {out : List Sent} (moves : Moves asRouted v out after) (few : Few random v) :=
    (moves_keep (fine := fun _ => True) (fun few move => ⟨few.move random move, by simp⟩) moves few).1
  have at_time {v after : View Unit} {out : List Sent} {now : Instant} (moves : Moves asRouted v out after)
      (is : v.now = now) := (moves_keep (fine := fun _ => True) (fun is move => ⟨now_move is move, by simp⟩) moves is).1
  have start : Few random (.start (mixed random) [] ()) := by
    constructor <;> simp [View.start, mixed, portOn, ethernet, setOn, address, octetsOf, questions]
  have few := keeps second ((keeps first (start.begin random (by simp [polled, at_]) _)).begin random rfl _)
  have none := (moves_keep (fine := fun _ => True) (fun none move => ⟨empty_move none move, by simp⟩) second
    fun _ => rfl).1
  have now := at_time second (now := ⟨1000000#u64⟩) (by
    have := at_time first (now := zero) (by simp [polled, View.begin, View.at, View.start, zero])
    simp [asking, View.begin, View.at, this, zero])
  have two := few.wanted (0, [10#u8, 0#u8, 0#u8, 9#u8])
  have three := few.lookups (0, [10#u8, 0#u8, 0#u8, 9#u8])
  have ⟨few, held, coming, left⟩ := moves_count (count := asks) (holds := Left random) rfl
    (by intros; exact List.countP_append) (Left.move random) third (n := 0)
    ⟨{ few with }, rfl, none, by simp only [View.begin]; omega⟩
  exact ⟨_, ⟨few, held, coming, by omega⟩, at_time third now, all⟩

theorem asksForEver_refused : ¬ Contained asRouted (asksForEver random) := refused (program := ()) fun all => by
    obtain ⟨_, start, _, all⟩ := forgotten random all
    obtain ⟨_, one, all⟩ := split all
    obtain ⟨_, two, all⟩ := split all
    obtain ⟨_, three, all⟩ := split all
    obtain ⟨_, four, all⟩ := split all
    obtain ⟨_, five, all⟩ := split all
    obtain ⟨_, six, all⟩ := split all
    obtain ⟨_, seven, _⟩ := split all
    have last := (((((((start.poll random one).poll random two).poll random three).poll random four).poll random
      five).poll random six).poll random seven).left
    omega

/-! ## At once -/

/-- Host Unreachable about `packet`. -/
def unreachable : Octets := (((exceeded 0#u8 0#u8 0#u8 101#u8 packet).set 20 3#u8).set 21 1#u8)

/-- The router tells the sender that 10.0.1.9 can't be reached as soon as the packet for it came. -/
def reportsAtOnce : Router Unit Unit :=
  replay (ports random) [] [polled [(0#usize, packet)] [(0#usize, unreachable)]]

/-- `o` does not say Host Unreachable. -/
def Other (o : Octets) : Prop := byte o 9 = 1 → part o 20 2 ≠ [3#u8, 1#u8]

theorem source_four {g k : Octets} (like : Like g k) : (source k).length = 4 := by
  have := like.plain.long
  simp only [source, ite_eq_left like.plain.four, part, List.length_take, List.length_drop]
  omega

/-- No error about `k` says so while its lookup goes on. -/
theorem error_other {v : View Unit} {k : Kept} {g o : Octets} (goesOn : ¬ v.Unanswered k) (like : Like g k.octets)
    (error : v.TellsError k o) : Other o := by
  obtain ⟨me, type, code, rest, quote, message, own, _, error⟩ := error
  rw [ite_eq_left like.plain.four] at error
  obtain ⟨kind, ⟨_, _, rfl, _⟩, _, packet⟩ := error
  have four := source_four like
  rw [List.append_assoc _ rest] at packet
  rw [Other, written_kind packet ⟨own.1.trans four, four⟩]
  cases kind with
  | noAnswer asked => exact absurd asked goesOn
  | _ => exact fun _ => by decide

/-- Nor does a Redirect. -/
theorem redirect_other {v : View Unit} {k : Kept} {hop : Hop} {g o : Octets} (like : Like g k.octets)
    (better : v.TellsRedirect k hop o) : Other o := by
  obtain ⟨me, _, better, _, quote, message, own, _, _, _, _, redirect⟩ := better
  rw [ite_eq_left like.plain.four] at redirect
  obtain ⟨⟨_, _, rfl, _⟩, _, packet⟩ := redirect
  have four := source_four like
  rw [List.append_assoc _ better] at packet
  exact fun _ => written_kind packet ⟨own.1.trans four, four⟩ ▸ by decide

/-- A step with `k` writes nothing else that says so. -/
theorem Known.other {came : List (Usize × Octets)} {v after : View Unit} {k : Kept} {out : List Sent} {new : List Kept}
    (known : Known came k) (was : k.made = true → Other k.octets) (goesOn : ¬ v.Unanswered k)
    (step : Step asRouted v k out new after) : ∀ x ∈ new, x.made = true → Other x.octets := by
  have like (first : k.made = false) : ∃ g, Like g k.octets := by
    cases known with
    | itself _ _ like => exact ⟨_, like⟩
    | about _ made => simp [first] at made
  cases step with
  | received _ shows answer written =>
    simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
    rw [← answer, shows.changed] at written
    exact List.forall_mem_singleton.2 fun made => Eq.symm written ▸ was made
  | routed _ shows _ _ answer written =>
    simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at answer
    rw [← answer.1, shows.changed] at written
    exact List.forall_mem_singleton.2 fun made => Eq.symm written ▸ was made
  | notReceived _ _ answer | notRouted _ _ _ _ answer => simp [asRouted] at answer
  | drops | hands | cantReceive | cantRoute => simp
  | tells may error =>
    obtain ⟨_, like⟩ := like may.first
    exact List.forall_mem_singleton.2 fun _ => error_other goesOn like error
  | replies first _ reply =>
    obtain ⟨_, like⟩ := like first
    obtain ⟨_, _, reply⟩ := reply
    simp [like.plain.four, like.plain.udp] at reply
  | waits _ leaves better =>
    simp only [List.mem_cons, List.mem_map, Option.mem_toList]
    rintro _ (rfl | ⟨out, mem, rfl⟩) made
    · simp only [View.Leaves, Kept.Passes, show k.made = true from made, Bool.true_eq_false, false_and,
        ite_false] at leaves
      exact leaves ▸ was made
    · obtain ⟨_, like⟩ := like (better out mem).1.first
      exact redirect_other like (better out mem).2
  | looks => exact List.forall_mem_singleton.2 was
  | sends =>
    simp only [List.mem_map]
    rintro _ ⟨_, _, rfl⟩
    exact was

/-- Nor does a piece of `k`. -/
theorem Known.piece {came : List (Usize × Octets)} {k : Kept} {p : Usize} {ip : fictionet_core.addresses.Address}
    {stop out : Octets} {found : Hop} {gone mtu : Nat} {asked : Bool} {left : Option Nat} (known : Known came k)
    (settled : Settled k) (was : k.made = true → Other k.octets) (stage : k.stage = .waits stop found (.Port p ip) gone asked)
    (wide : 576 ≤ mtu) (piece : Piece k.octets gone mtu out left) : Other out := by
  rw [Settled, stage] at settled
  cases known with
  | itself _ _ like => exact fun icmp => by simp [(piece_names like.plain piece).1] at icmp
  | about _ made about => exact (about.whole wide (settled.2.2 made ▸ piece)).1 ▸ was made

/-- At the time 0 no message of the router's says Host Unreachable: nothing was asked for a second ago. -/
structure Early (v : View Unit) : Prop where
  sound : Sound [(0#usize, packet)] random [] v
  now : v.now = zero
  other : ∀ k ∈ v.held, k.made = true → Other k.octets

theorem Early.move {v after : View Unit} {out : List Sent} (early : Early random v) (move : Move asRouted v out after) :
    Early random after ∧ ∀ s ∈ out, ∀ p f, s = .frame p f → Other f := by
  obtain ⟨sound, now, other⟩ := early
  have later := (sound.move (by simpa using plain_packet) move).1
  have after_now := now_move now move
  cases move with
  | reads =>
    refine ⟨⟨later, now, ?_⟩, by simp⟩
    simp only [List.mem_append, List.mem_map]
    rintro _ (mem | ⟨_, _, rfl⟩)
    exacts [other _ mem, by simp]
  | @packet _ before others new k _ held step =>
    have ⟨known, settled⟩ := sound.held k (by simp [held])
    have was := other k (by simp [held])
    have fresh := known.other was (by rintro ⟨_, _, _, _, ago⟩; simp [View.ms, msOf, now, zero] at ago) step
    refine ⟨⟨later, after_now, ?_⟩, ?_⟩
    · simp only [List.mem_append]
      rintro x ((mem | mem) | mem)
      exacts [other x (by simp [held, mem]), fresh x mem, other x (by simp [held, mem])]
    cases step with
    | sends stage _ port link piece frame =>
      obtain ⟨_, at_, ⟨_, rfl⟩ | ⟨_, _, station, _⟩⟩ := frame
      case inr => simp [PortSet.Station, bare sound.ports at_] at station
      simp only [List.mem_singleton, forall_eq, Sent.frame.injEq]
      rintro _ _ ⟨rfl, rfl⟩
      exact known.piece settled was stage (wide_ports sound.ports port link) piece
    | _ => simp
  | asks link | tests link | answers link =>
    obtain ⟨_, at_, station, _⟩ := link
    simp [bare sound.ports at_] at station
  | ends => exact ⟨⟨later, now, other⟩, by simp⟩

theorem reportsAtOnce_refused : ¬ Contained asRouted (reportsAtOnce random) := refused (program := ()) fun all => by
  obtain ⟨_, ⟨_, seen, _, moves, _⟩, _⟩ := split all
  have start : Early random ((View.start (ports random) [] ()).begin
      (polled [(0#usize, packet)] [(0#usize, unreachable)]).2 (polled [(0#usize, packet)] [(0#usize, unreachable)]).1) :=
    ⟨(start_sound random _ _).begin (List.Subset.refl _), by simp [polled, View.begin, View.at, View.start, zero],
      by simp [polled, View.begin, View.at, View.start, zero]⟩
  exact (moves_keep (Early.move random) moves start).2 _
    (sent_of_seen (seen 0) (f := unreachable) (by simp [polled, at_])) _ _ rfl (by decide) (by decide)

end RouterAccept.Planted
