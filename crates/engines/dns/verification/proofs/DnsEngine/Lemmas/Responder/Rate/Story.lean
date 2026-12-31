import DnsEngine.Lemmas.Responder.Rate.Build
import DnsEngine.Lemmas.Responder.Rate.Prefix

/-! # What the calls of a rate limit leave in its table

`Story` is a run of a rate limit as its table sees it: the calls so far, and the rows after them. Every run of the one that runs is such a story
(`run_story`). What is true of an account from its first reply on, and stays true with each reply that is counted on it, is true of every
account in the table (`Story.good`), and so of the account that a reply was held back on (`Story.held`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses (Address Endpoint)
open responder.rate (Account Config Verdict)
open DnsEffect.Responder.Rate

set_option autoImplicit false

namespace DnsRate

/-- The calls that one network made. -/
def own (settings : Config) (network : Bool × List Bool) (asked : List Asked) : List Asked :=
  asked.filter fun one => networkOf settings one.client.address = network

/-- The rows after these calls, when the account of an address is kept under `keep` of it. -/
inductive Story (settings : Config) (keep : Address → Address) (accounts : Nat) : List Asked → List Account → Prop
  | new {rows : List Account} (length : rows.length = accounts) (free : ∀ row ∈ rows, row.turn.val = 0) : Story settings keep accounts [] rows
  | reply {asked : List Asked} {rows rows' : List Account} (one : Asked) (before : Story settings keep accounts asked rows)
      (counts : Counts settings (keep one.client.address) one.second (min U64.max (asked.length + 1)) rows one.verdict rows') :
      Story settings keep accounts (asked ++ [one]) rows'

/-- `keep` gives two addresses the same account exactly when they are of the same network. -/
def Keeps (settings : Config) (keep : Address → Address) : Prop := ∀ a b, keep a = keep b ↔ networkOf settings a = networkOf settings b

variable {settings : Config} {keep : Address → Address} {accounts : Nat} {asked : List Asked} {rows : List Account}

theorem Story.length (story : Story settings keep accounts asked rows) : rows.length = accounts := by
  induction story with
  | new length => exact length
  | reply one _ counts ih => cases counts <;> simpa using ih

/-- No network has two accounts. -/
theorem Story.single (story : Story settings keep accounts asked rows) :
    ∀ {i j : Nat} {a b : Account} {at_ : Address}, rows[i]? = some a → rows[j]? = some b → Holds at_ a → Holds at_ b → i = j := by
  induction story with
  | new _ free => exact fun there _ holds _ => absurd (free _ (List.mem_of_getElem? there)) holds.1
  | reply _ _ counts ih =>
    intro i j a b at_ thereA thereB holdsA holdsB
    have same := holdsA.2.trans holdsB.2.symm
    cases counts with
    | @own place _ _ there holds now_ =>
      have := @ih i place
      have := @ih place j
      grind [Holds]
    | made there none _ now_ => grind [Holds]
    | lost => exact ih thereA thereB holdsA holdsB

/-- What is true of an account from its first reply on, and stays true with each reply that is counted on it. The calls are those of its network. -/
structure Lasts (settings : Config) (Good : List Asked → Account → Prop) : Prop where
  full {calls : List Asked} {one : Asked} {new : Account} (counted : Full settings one.second one.verdict new) : Good (calls ++ [one]) new
  earned {calls : List Asked} {one : Asked} {old new : Account} (before : Good calls old) (sound : Sound settings old)
    (counted : Earned settings old one.second one.verdict new) : Good (calls ++ [one]) new

variable {Good : List Asked → Account → Prop}

theorem own_append {network : Bool × List Bool} {one : Asked} :
    own settings network (asked ++ [one]) = own settings network asked ++ if networkOf settings one.client.address = network then [one] else [] := by
  simp only [own, List.filter_append, List.filter_cons, List.filter_nil, decide_eq_true_eq]

theorem Story.good (keeps : Keeps settings keep) (lasts : Lasts settings Good) (story : Story settings keep accounts asked rows)
    (address : Address) : ∀ row ∈ rows, Holds (keep address) row → Good (own settings (networkOf settings address) asked) row := by
  induction story with
  | new _ free => exact fun row member holds => absurd (free row member) holds.1
  | @reply asked rows rows' one before counts ih =>
    intro row member holds
    obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp member
    /- The rows before the call hold what they held, unless they were this network's. -/
    have other : ∀ row ∈ rows, Holds (keep address) row → ¬ Holds (keep one.client.address) row →
        Good (own settings (networkOf settings address) (asked ++ [one])) row := by
      intro row member holds different
      rw [own_append, ite_eq_right fun same => different (by rwa [(keeps _ _).mpr same]), List.append_nil]
      exact ih row member holds
    /- The row of the call holds this network's account now. -/
    have here : ∀ new, Holds (keep one.client.address) new → Holds (keep address) new →
        Good (own settings (networkOf settings one.client.address) asked ++ [one]) new →
        Good (own settings (networkOf settings address) (asked ++ [one])) new := by
      intro new now_ holds good
      have same := (keeps _ _).mp (now_.2.symm.trans holds.2)
      rwa [own_append, ite_eq_left same, ← same]
    cases counts with
    | @own place old new _ there' holds' now_ used sound counted =>
      by_cases at_ : j = place
      · obtain rfl : new = row := by grind
        refine here new now_ holds (counted.elim (lasts.full ·.toFull) (lasts.earned ?_ sound))
        have same := now_.2.symm.trans holds.2
        exact (keeps _ _).mp same ▸ ih old (List.mem_of_getElem? there') (same ▸ holds')
      · have there : rows[j]? = some row := by grind
        exact other row (List.mem_of_getElem? there) holds fun holds => at_ (before.single there there' holds holds')
    | @made place old new _ there' none oldest now_ used counted =>
      rcases List.mem_or_eq_of_mem_set member with member | rfl
      · exact other row member holds (none row member)
      · exact here row now_ holds (lasts.full counted)
    | lost none last sent => exact other row member holds (none row member)

/-- The last call was counted on what a story left. -/
theorem Story.last {one : Asked} (story : Story settings keep accounts (asked ++ [one]) rows) : ∃ before, Story settings keep accounts asked before ∧
    Counts settings (keep one.client.address) one.second (min U64.max (asked.length + 1)) before one.verdict rows := by
  generalize whole : asked ++ [one] = all at story
  cases story with
  | new => simp at whole
  | @reply _ before _ _ story counts =>
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp whole
    exact ⟨before, story, counts⟩

/-- The run up to any of its calls is a run. -/
theorem Story.earlier {later : List Asked} (story : Story settings keep accounts (asked ++ later) rows) :
    ∃ before, Story settings keep accounts asked before := by
  induction later using List.reverseRecOn generalizing rows with
  | nil => exact ⟨rows, by simpa using story⟩
  | append_singleton later one ih =>
    obtain ⟨before, story, -⟩ := Story.last (List.append_assoc asked later [one] ▸ story)
    exact ih story

/-- A reply is held back on an account of its network that owes. -/
theorem Story.held (keeps : Keeps settings keep) (lasts : Lasts settings Good) {one : Asked}
    (story : Story settings keep accounts (asked ++ [one]) rows) (held : one.verdict ≠ .Send) :
    ∃ row, Good (own settings (networkOf settings one.client.address) (asked ++ [one])) row ∧ row.balance.val < 0 := by
  obtain ⟨before, -, counts⟩ := story.last
  cases counts with
  | @own place old new _ there holds now_ used _ counted =>
    refine ⟨new, story.good keeps lasts _ new (List.mem_set (List.getElem?_eq_some_iff.mp there).1 _) now_, ?_⟩
    exact counted.elim (absurd ·.sent held) (·.debited.held held)
  | made there none oldest now_ used counted => exact absurd counted.sent held
  | lost none last sent => exact absurd sent held

variable {T : Type} {ref : core.convert.AsRef T (Slice Account)} {put : core.convert.AsMut T (Slice Account)}

/-- A rate limit that was made has settings in their ranges, and no account yet. -/
theorem new_ok (lawful : DnsResponderArena.Lawful ref put) {table : T} {s : responder.rate.RateLimit T} (room : (engine ref put).holds table accounts)
    (made : (engine ref put).build settings table = ok (.Ok s)) : outOfRange settings accounts = none ∧
      ∃ rows, Has ref settings s rows 0 ∧ rows.length = accounts ∧ ∀ row ∈ rows, row.turn.val = 0 := by
  obtain ⟨table, reads, rfl⟩ := room
  have built := build_ok lawful settings reads
  split at built
  · obtain ⟨s, rows, runs, has⟩ := built
    obtain rfl : s = _ := by simpa [engine, runs] using made
    exact ⟨by assumption, rows, has⟩
  · simp_all [engine]

/-- The settings of a rate limit that runs are in their ranges. -/
theorem run_settings (lawful : DnsResponderArena.Lawful ref put) {s : responder.rate.RateLimit T}
    (run : Run (engine ref put) settings accounts asked s) : outOfRange settings accounts = none := by
  induction run with
  | new room made => exact (new_ok lawful room made).1
  | reply _ _ ih => exact ih

/-- What the proofs use of settings in their ranges. -/
theorem in_range (inRange : outOfRange settings accounts = none) : (1 ≤ settings.window_s.val ∧ settings.window_s.val ≤ 3600) ∧
    (settings.responses_per_second.val ≠ 0 → accounts ≠ 0) := by
  unfold outOfRange at inRange
  split_ifs at inRange
  omega

/-- Every run of the rate limit that runs is a story, if a rate is set. -/
theorem run_story (lawful : DnsResponderArena.Lawful ref put) (limited : settings.responses_per_second.val ≠ 0) :
    ∃ keep, Keeps settings keep ∧ ∀ {accounts asked s}, Run (engine ref put) settings accounts asked s →
      ∃ rows, Has ref settings s rows (min U64.max asked.length) ∧ Story settings keep accounts asked rows := by
  obtain ⟨keep, keeps, isPrefix⟩ := exists_prefix settings
  refine ⟨keep, keeps, fun run => ?_⟩
  induction run with
  | new room made =>
    obtain ⟨-, rows, has, length, free⟩ := new_ok lawful room made
    exact ⟨rows, by simpa using has, .new length free⟩
  | @reply asked s s' client ms verdict before call ih =>
    obtain ⟨rows, has, story⟩ := ih
    have window := (in_range (run_settings lawful before)).1
    obtain ⟨_, _, rows', runs, has', counts⟩ := reply_ok lawful limited window has (isPrefix ref put s client has.config) ms
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [engine, runs] using call
    rw [show min U64.max (min U64.max asked.length + 1) = min U64.max (asked.length + 1) by omega] at has' counts
    exact ⟨rows', by simpa using has', .reply _ story counts⟩

end DnsRate
