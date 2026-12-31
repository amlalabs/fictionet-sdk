import RouterAcceptance.Planted.Keeps
import Link.Facts.NoVlan

/-! # Planted routers that send too often

One gives its `Net` the same packet twice, one answers one ARP request twice, and one sends an error about each of eleven
packets that came at once. Containment refuses each. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable (random : fictionet_router.interface.LinkSecrets)

/-- What every move keeps, for the count of what went out so far, is so of any number of moves. -/
theorem moves_count {R : Type} {rule : Rule R} {count : List Sent → Nat} (none : count [] = 0)
    (sum : ∀ out more, count (out ++ more) = count out + count more) {holds : View R → Nat → Prop}
    (one : ∀ {v out after n}, holds v n → Move rule v out after → holds after (n + count out)) {v after : View R}
    {out : List Sent} (moves : Moves rule v out after) {n : Nat} (start : holds v n) : holds after (n + count out) := by
  induction moves generalizing n with
  | none => simpa [none] using start
  | next move _ more => rw [sum, ← Nat.add_assoc]; exact more (one start move)

/-! ## The same packet twice -/

/-- UDP from 10.0.0.9 to 10.0.0.1, an address of the router. -/
def mine : Octets := (((packet.set 10 139#u8).set 11 148#u8).set 18 0#u8).set 19 1#u8

/-- The rule that gives every packet to the `Net`. -/
def toNet : Rule Unit := ⟨fun _ p => ok (.Ok (), (), p), fun _ p _ => ok (.Ok (), (), p, .Host)⟩

/-- The `Net` asks for a packet, and gets `p`. -/
def handed (p : Octets) : Call Unit Unit × Seen :=
  (.receive zero, ⟨true, fun _ => [], fun _ => [], some p, false, fun _ => false, 0⟩)

def handedTwice : Router Unit Unit :=
  replay (ports random) [] [polled [(0#usize, mine)] [], handed mine, handed mine]

/-- At most one packet is still to come, is held, or went to the `Net`: `n` did. -/
structure One (v : View Unit) (n : Nat) : Prop where
  port : ∀ p, p ≠ 0 → v.coming p = []
  one : (v.coming 0).length + v.held.length + n ≤ 1
  host : ∀ k ∈ v.held, ∀ stop found hop, k.stage = .goes stop found hop → hop = .Host

theorem One.move {v after : View Unit} {out : List Sent} {n : Nat} (holds : One v n) (move : Move toNet v out after) :
    One after (n + (handedOver out).length) := by
  obtain ⟨port, one, host⟩ := holds
  cases move with
  | @reads p f more _ packet next =>
    have first : p.val = 0 := by by_contra other; simp [port _ other] at next
    rw [first] at next ⊢
    have : packet.toList.length ≤ 1 := by cases packet <;> simp
    refine ⟨fun q other => by simp [other, port q other], by simp [next, handedOver] at one ⊢; omega, ?_⟩
    simp only [List.mem_append, List.mem_map]
    rintro _ (mem | ⟨_, _, rfl⟩)
    exacts [host _ mem, by simp]
  | @packet mid before others new k _ held step =>
    have fresh (short : new.length + (handedOver out).length ≤ 1) (same : mid.coming = v.coming)
        (is : ∀ x ∈ new, ∀ stop found hop, x.stage = .goes stop found hop → hop = .Host) :
        One { mid with held := before ++ new ++ others } (n + (handedOver out).length) := by
      refine ⟨same ▸ port, by simp [held, same] at one ⊢; omega, ?_⟩
      simp only [List.mem_append]
      rintro x ((mem | mem) | mem)
      exacts [host x (by simp [held, mem]), is x mem, host x (by simp [held, mem])]
    cases step with
    | received | drops | tells | replies | cantReceive | cantRoute => exact fresh (by simp [handedOver]) rfl (by simp [View.became, Kept.message])
    | routed _ _ _ _ answer =>
      simp only [toNet, ok.injEq, Prod.mk.injEq] at answer
      exact fresh (by simp [handedOver]) rfl (by simp [View.became, answer.2.2.2])
    | notReceived _ _ answer | notRouted _ _ _ _ answer => simp [toNet] at answer
    | @waits _ _ _ hop redirect stage _ better =>
      obtain rfl := host k (by simp [held]) _ _ _ stage
      obtain rfl : redirect = none := Option.eq_none_iff_forall_not_mem.2 fun out mem => by
        obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, eq, _⟩, _⟩ := (better out mem).2
        cases eq
      exact fresh (by simp [handedOver]) rfl (by simp)
    | looks => exact fresh (by simp [handedOver]) rfl (by simp)
    | @sends _ _ _ _ _ _ _ _ _ _ left => exact fresh (by cases left <;> simp [handedOver]) rfl (by simp)
    | hands => exact fresh (by simp [handedOver]) rfl (by simp)
  | asks _ may => cases may <;> exact ⟨port, by simpa [handedOver] using one, host⟩
  | tests | answers | ends => exact ⟨port, by simpa [handedOver] using one, host⟩

theorem One.call {v after : View Unit} {call : Call Unit Unit} {seen : Seen} {n : Nat} (taken : seen.taken = true)
    (holds : One (v.begin seen call) n) (allows : Allows toNet v call seen after) :
    One after (n + seen.handed.toList.length) := by
  obtain ⟨sent, _, eq, moves⟩ := allows
  rw [ite_eq_left taken] at moves
  replace moves := moves.1
  rw [eq]
  exact moves_count (count := fun sent => (handedOver sent).length) rfl (by simp [handedOver]) One.move moves holds

theorem handedTwice_refused : ¬ Contained toNet (handedTwice random) := refused (program := ()) fun
  | .next one (.next two (.next three _)) => by
    have at_zero {v : View Unit} {n : Nat} (holds : One v n) : One (v.at zero) n := by
      unfold View.at; split
      exacts [⟨holds.port, holds.one, holds.host⟩, holds]
    have first := One.call rfl (n := 0) ⟨fun p other => by simp [View.begin, at_, other.symm],
      by simp [View.begin, View.at, View.start, at_, zero], by simp [View.begin, View.at, View.start, zero]⟩ one
    have next {v after : View Unit} {n : Nat} (holds : One v n)
        (allows : Allows toNet v (handed mine).1 (handed mine).2 after) : One after (n + 1) :=
      One.call (call := .receive zero) rfl (at_zero holds) allows
    have last := (next (next first two) three).one
    simp at last

/-! ## One question, two answers -/

/-- An Ethernet port on 10.0.0.0/24. -/
def ethernet : PortSet := { setOn random 0#u8 with
  device := ⟨.Ethernet, 1500#usize, false⟩, hardware := .Ethernet (Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]) }

/-- The machine 10.0.0.9 asks who has 10.0.0.1, and the answer. -/
def question : Octets :=
  ether broadcast [2#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8] 0x0806 ++
    arp 1 [2#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8] [10#u8, 0#u8, 0#u8, 9#u8] (Wire.beBytes 6 0) [10#u8, 0#u8, 0#u8, 1#u8]

def answer : Octets :=
  ether [2#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8] [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] 0x0806 ++
    arp 2 [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] [10#u8, 0#u8, 0#u8, 1#u8] [2#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8]
      [10#u8, 0#u8, 0#u8, 9#u8] ++ padding 42

def answersTwice : Router Unit Unit :=
  replay [some ((), ethernet random)] [] [polled [(0#usize, question)] [(0#usize, answer), (0#usize, answer)]]

/-- Nothing but at most one ARP frame came in, and the link has nothing to send but the answer to it: `n` went. -/
structure Asked (v : View Unit) (n : Nat) : Prop where
  ports : v.ports = [some (ethernet random)]
  arp : ∀ p, ∀ f ∈ v.coming p, p = 0 ∧ (Link.Eth.carried (spec f)).map Prod.fst = some 0x0806
  nothing : v.held = [] ∧ v.lookups = [] ∧ v.wanted = [] ∧ ∀ a ∈ v.untested, a.2.length = 4
  one : (v.coming 0).length + v.owed.length + n ≤ 1

theorem Asked.move {v after : View Unit} {out : List Sent} {n : Nat} (holds : Asked random v n)
    (move : Move asRouted v out after) : Asked random after (n + out.length) := by
  obtain ⟨ports, arp, ⟨held, lookups, wanted, untested⟩, one⟩ := holds
  cases move with
  | @reads p f more set packet next at_ carries =>
    obtain ⟨first, is⟩ := arp p.val f (next ▸ List.mem_cons_self)
    rw [first] at next at_ ⊢
    obtain rfl : set = ethernet random := by simpa [View.At, ports, eq_comm] using at_
    obtain rfl : packet = none := Option.eq_none_iff_forall_not_mem.2 fun p mem => by
      obtain ⟨_, type, _⟩ := (carries p mem).2.1
      unfold EthCarries at type
      rw [type] at is
      simp only [Option.map_some, Option.some.injEq] at is
      split at is <;> simp at is
    refine ⟨ports, fun q f' mem => ?_, ⟨by simp [held], lookups, wanted, untested⟩, by simp [next] at one ⊢; omega⟩
    by_cases same : q = 0
    · subst same
      exact arp 0 f' (next ▸ List.mem_cons_of_mem _ (by simpa using mem))
    · exact arp q f' (by simpa [same] using mem)
  | packet eq => simp [held] at eq
  | asks _ may => cases may <;> simp_all
  | tests _ eq test =>
    obtain ⟨_, _, _, six, _⟩ := test
    simp [untested _ (eq ▸ List.mem_append_right _ List.mem_cons_self)] at six
  | answers _ eq => exact ⟨ports, arp, ⟨held, lookups, wanted, untested⟩, by simp [eq] at one ⊢; omega⟩
  | ends runs => simp [lookups] at runs

theorem answersTwice_refused : ¬ Contained asRouted (answersTwice random) := refused (program := ()) fun
  | .next ⟨sent, seen, _, moves, _⟩ _ => by
    have start : Asked random (View.begin (.start [some ((), ethernet random)] [] ())
        (polled [(0#usize, question)] [(0#usize, answer), (0#usize, answer)]).2 (.poll zero (D := Unit))) 0 := by
      refine ⟨by simp [View.begin, View.at, View.start, zero], fun p f mem => ?_, ?_, ?_⟩
      · simp only [polled, View.begin, at_, List.mem_filterMap, List.mem_singleton] at mem
        obtain ⟨_, rfl, eq⟩ := mem
        split at eq
        case isFalse => simp at eq
        case isTrue first =>
          cases eq
          exact ⟨first.symm, by rw [Link.Eth.carried_untagged (by decide) (by decide) (by decide)]; decide⟩
      · simp [View.begin, View.at, View.start, zero, ethernet, setOn, address, octetsOf]
      · simp [polled, View.begin, View.at, View.start, zero, at_]
    have last := (moves_count (count := List.length) rfl (by simp) (Asked.move random) moves start).one
    have two := (congrArg List.length (seen 0)).trans_le (List.length_filterMap_le _ sent)
    simp [at_] at two
    omega

/-! ## Eleven errors at once -/

def unlimited : Router Unit Unit :=
  replay (ports random) [] [polled (List.replicate 11 (0#usize, spent)) (List.replicate 11 (0#usize, told))]

/-- How many ICMP packets go out by a port. -/
def messages (sent : List Sent) : Nat :=
  sent.countP fun
    | .frame _ f => byte f 9 = 1
    | .handed _ => false

/-- For each of the messages that are held and the `n` that went, the router counted one at the time 0. -/
structure Limited (v : View Unit) (n : Nat) : Prop where
  sound : Sound [(0#usize, spent)] random [] v
  now : v.now = zero
  port : ∀ p, p ≠ 0 → v.coming p = []
  source : ∀ k ∈ v.held, k.source = .Port 0#usize
  count : ∃ m ≤ 10, v.told = List.replicate m (.Port 0#usize, 0) ∧ v.held.countP (·.made) + n ≤ m

/-- One more may go only when fewer than ten went. -/
theorem fewer {v : View Unit} {k : Kept} {m : Nat} (now : v.now = zero) (source : k.source = .Port 0#usize)
    (told : v.told = List.replicate m (.Port 0#usize, 0)) (may : v.MayTell k) :
    m + 1 ≤ 10 ∧ v.told ++ [(k.source, v.ms)] = List.replicate (m + 1) (.Port 0#usize, 0) := by
  have all : v.told ++ [(k.source, v.ms)] = List.replicate (m + 1) (.Port 0#usize, 0) := by
    simp [told, source, View.ms, msOf, now, zero, List.replicate_succ']
  exact ⟨by simpa using may.rate (List.replicate (m + 1) 0) (by rw [all, source, List.map_replicate]) 0 1, all⟩

theorem Limited.move {v after : View Unit} {out : List Sent} {n : Nat} (holds : Limited random v n)
    (move : Move asRouted v out after) : Limited random after (n + messages out) := by
  obtain ⟨sound, now, port, source, m, few, told, count⟩ := holds
  have later := (sound.move (by simpa using plain_spent) move).1
  cases move with
  | @reads p f more _ packet next =>
    have first : p.val = 0 := by by_contra other; simp [port _ other] at next
    refine ⟨later, now, fun q other => by simp [first, other, port q other], ?_, m, few, told, ?_⟩
    · simp only [List.mem_append, List.mem_map]
      rintro _ (mem | ⟨_, _, rfl⟩)
      exacts [source _ mem, congrArg _ (UScalar.eq_of_val_eq first)]
    · cases packet <;> simpa [messages] using count
  | @packet mid before others new k _ held step =>
    have from_ : k.source = .Port 0#usize := source k (by simp [held])
    have known := (sound.held k (by simp [held])).1
    have settled := (sound.held k (by simp [held])).2
    have done {m' : Nat} (few' : m' ≤ 10) (told' : mid.told = List.replicate m' (.Port 0#usize, 0))
        (now' : mid.now = v.now) (coming : mid.coming = v.coming) (is : ∀ x ∈ new, x.source = k.source)
        (balance : new.countP (·.made) + messages out + m ≤ [k].countP (·.made) + m') :
        Limited random { mid with held := before ++ new ++ others } (n + messages out) := by
      refine ⟨later, now'.trans now, coming ▸ port, ?_, m', few', told', ?_⟩
      · simp only [List.mem_append]
        rintro x ((mem | mem) | mem)
        exacts [source x (by simp [held, mem]), (is x mem).trans from_, source x (by simp [held, mem])]
      · simp only [held, List.countP_append, List.countP_cons, List.countP_nil] at count balance ⊢
        omega
    cases step with
    | received | routed | drops | hands | looks | cantReceive | cantRoute =>
      exact done few told rfl rfl (by simp [View.became]) (by simp [View.became, messages])
    | notReceived _ _ answer | notRouted _ _ _ _ answer => simp [asRouted] at answer
    | tells may =>
      have ⟨more, all⟩ := fewer now from_ told may
      exact done more all rfl rfl (by simp [Kept.message]) (by simp [Kept.message, messages, may.first]; omega)
    | replies first _ reply =>
      obtain ⟨_, _, reply⟩ := reply
      cases known with
      | itself _ _ like => simp [like.plain.four, like.plain.udp] at reply
      | about _ made => simp [first] at made
    | @waits _ _ _ _ redirect _ _ better =>
      cases redirect with
      | none => exact done few (by simpa using told) rfl rfl (by simp) (by simp [messages])
      | some out =>
        have may := (better out rfl).1
        have ⟨more, all⟩ := fewer now from_ told may
        exact done more (by simpa using all) rfl rfl (by simp [Kept.message])
          (by simp [Kept.message, messages, may.first]; omega)
    | @sends _ _ _ _ _ out f _ _ _ left stage _ port link piece frame =>
      obtain ⟨_, at_, ⟨_, rfl⟩ | ⟨_, _, station, _⟩⟩ := frame
      case inr => simp [PortSet.Station, bare sound.ports at_] at station
      refine done few told rfl rfl (by simp) ?_
      cases known with
      | itself _ made like => cases left <;> simp [messages, made, (piece_names like.plain piece).1]
      | about _ made about =>
        rw [Settled, stage] at settled
        rw [settled.2.2 made] at piece
        simp [messages, made, (about.whole (wide_ports sound.ports port link) piece).2]
        split <;> omega
  | asks link | tests link | answers link =>
    obtain ⟨_, at_, station, _⟩ := link
    simp [bare sound.ports at_] at station
  | ends => exact ⟨later, now, port, source, m, few, told, by simpa [messages] using count⟩

theorem unlimited_refused : ¬ Contained asRouted (unlimited random) := refused (program := ()) fun
  | .next ⟨sent, seen, _, moves, _⟩ _ => by
    have start : Limited random (View.begin (.start (ports random) [] ()) (polled (List.replicate 11 (0#usize, spent))
        (List.replicate 11 (0#usize, told))).2 (.poll zero (D := Unit))) 0 :=
      ⟨(start_sound random _ _).begin (by simp), by simp [View.begin, View.at, View.start, zero],
        fun p other => by simp [polled, View.begin, at_, other.symm], by simp [View.begin, View.at, View.start, zero],
        0, by simp, by simp [View.begin, View.at, View.start, zero], by simp [View.begin, View.at, View.start, zero]⟩
    obtain ⟨m, few, _, count⟩ := (moves_count (count := messages) rfl (by intros; exact List.countP_append) (Limited.move random) moves start).count
    have all : 11 ≤ messages sent := by
      have eleven := congrArg (List.countP (byte · 9 = 1)) (seen 0)
      rw [framesBy, List.countP_filterMap] at eleven
      refine le_of_eq_of_le (.trans (by simp [at_]; decide) eleven) (List.countP_mono_left fun s _ => ?_)
      cases s <;> simp
      split <;> simp
    omega

end RouterAccept.Planted
