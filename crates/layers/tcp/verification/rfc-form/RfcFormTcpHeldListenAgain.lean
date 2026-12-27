import RfcFormTcpHeldActiveOpen

/-! # A passive OPEN stays with its record as it returns to LISTEN

A connection log that returns to LISTEN carries the record's passive OPEN to
the next (`listenCarried`), and both readings of a record return to LISTEN at
the same places (`HostForm.ToListenOk`). So where one reading's log holds the
OPEN, the other's does too. -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-- `ToListenOk` of one record's logs. -/
def ReturnsToListen {Message : Type} (zs : List (Inc Message)) : Prop :=
  ∀ (k : Nat) (z : Inc Message), zs[k]? = some z → ended z.proto = true →
    nextStart z.toConn = .listen → ∃ w, zs[k + 1]? = some w ∧ w.start = .listen

/-- `e` is in the log `l` before its first protocol event. -/
def InFront {Message : Type} (e : Ev Message) (l : List (Ev Message)) : Prop :=
  ∃ a b, l = a ++ b ∧ proj (entries a) = [] ∧ e ∈ a

theorem InFront.mem {Message : Type} {e : Ev Message} {l : List (Ev Message)} (h : InFront e l) :
    e ∈ l := by
  obtain ⟨a, b, rfl, -, member⟩ := h
  exact List.mem_append_left _ member

/-- What is before the first protocol event is carried to LISTEN. -/
theorem InFront.carried {Message : Type} {e : Ev Message} {l : List (Ev Message)}
    (h : InFront e l) (ag : Agreed) : e ∈ listenCarried ag l := by
  obtain ⟨a, b, rfl, quiet, member⟩ := h
  unfold listenCarried startPrefix
  refine List.mem_append_left _ ?_
  set good := (List.range ((a ++ b).length + 1)).filter fun n =>
    phase ag (proj (entries ((a ++ b).take n))) == .start with hgood
  have inGood : a.length ∈ good := by
    rw [hgood, List.mem_filter]
    refine ⟨by simp, ?_⟩
    simp only [List.take_left']
    rw [quiet]
    rfl
  have sorted : good.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  obtain ⟨m, last⟩ : ∃ m, good.getLast? = some m :=
    ⟨_, List.getLast?_eq_some_getLast (List.ne_nil_of_mem inGood)⟩
  have le : a.length ≤ m := by
    obtain ⟨front, eq⟩ := List.getLast?_eq_some_iff.mp last
    rw [eq] at inGood sorted
    rcases List.mem_append.mp inGood with h | h
    · exact Nat.le_of_lt ((List.pairwise_append.mp sorted).2.2 _ h m List.mem_cons_self)
    · exact Nat.le_of_eq (List.mem_singleton.mp h)
  rw [last, Option.getD_some, List.take_append]
  exact List.mem_append_left _ (by rwa [List.take_of_length_le le])

/-- Where the first reading returns to LISTEN, the second does too, and
carries what its log held before the first protocol event. -/
theorem listen_next {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (back : ReturnsToListen ys)
    {k : Nat} {x y : Inc Message} (atX : xs[k]? = some x) (atY : ys[k]? = some y)
    (closed : ended x.proto = true) (next : nextStart x.toConn = .listen) :
    ∃ w, ys[k + 1]? = some w ∧ w.start = .listen ∧ proj (entries w.carried) = [] ∧
      ∀ e, InFront e y.log → e ∈ w.carried := by
  obtain ⟨y', atY', start, rel, -⟩ :=
    align_same left right cleanReopen cleanListen atX (proto_ne_nil_of_ended closed)
  rw [atY] at atY'
  obtain rfl := Option.some.inj atY'
  have nextY : nextStart y.toConn = .listen :=
    (nextStart_protoRel (b₁? := none) (b₂? := none) start.reopened_iff rel closed rfl).symm.trans next
  obtain ⟨w, atW, listen⟩ := back k y atY ((ended_protoRel rel).symm.trans closed) nextY
  obtain ⟨b, ⟨-, -, carried⟩, -, -⟩ := follows_at none ys k y w right.2.1 atY atW
  change (match w.start with
    | .fresh => _ | .listen => w.carried = listenCarried y.agreed y.toConn.log
    | .reopened => _ | .resumed _ => _) at carried
  rw [listen] at carried
  refine ⟨w, atW, listen, ?_, fun e front => ?_⟩
  · rw [carried, proj_listenCarried, ← startPrefix_proj_protoRel (a₁ := x.agreed) (l₁ := x.log) rel]
    exact cleanListen x (List.mem_of_getElem? atX) next
  · rw [carried]
    exact front.carried y.agreed

/-- An OPEN a log carries comes from the log before it, which returned to
LISTEN. -/
theorem open_carried {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    {k : Nat} {z w : Inc Message} (atZ : zs[k]? = some z) (atW : zs[k + 1]? = some w)
    {e : Ev Message} (isOpen : e.isOpen = true) (member : e ∈ w.carried) :
    nextStart z.toConn = .listen ∧ e ∈ z.log := by
  obtain ⟨b, ⟨-, how, carried⟩, -, -⟩ := follows_at none zs k z w reads.2.1 atZ atW
  change (match w.start with
    | .fresh => w.carried = []
    | .listen => w.carried = listenCarried z.agreed z.toConn.log
    | .reopened => ∃ x y m, z.toConn.log.getLast? = some (.entry (.received x m)) ∧
        y.d.action = .process ∧ w.carried = reopenCarried z.toConn.log y m
    | .resumed _ => False) at carried
  cases hs : w.start with
  | fresh => rw [hs] at carried; rw [carried] at member; cases member
  | resumed _ => rw [hs] at carried; cases carried
  | reopened =>
    rw [hs] at carried
    obtain ⟨-, y, m, -, -, eq⟩ := carried
    rw [eq] at member
    unfold reopenCarried settingsCarried at member
    rcases List.mem_append.mp member with h | h
    · have setting := (List.mem_filter.mp h).2
      simp [not_setting_of_isOpen isOpen] at setting
    · rw [List.mem_singleton.mp h] at isOpen
      cases isOpen
  | listen =>
    rw [hs] at carried
    refine ⟨?_, mem_listenCarried (carried ▸ member)⟩
    rcases how with h | ⟨h, _⟩
    · exact h.symm.trans hs
    · exact h

/-- An OPEN in an ended log of the first reading is in the second reading's
log at the same place, before its first protocol event. -/
theorem open_inFront {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (back : ReturnsToListen ys)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl) {e : Ev Message} (isOpen : e.isOpen = true) :
    ∀ (k : Nat) (x y : Inc Message), xs[k]? = some x → ys[k]? = some y → ended x.proto = true →
      e ∈ x.log → InFront e y.log
  | 0, x, y, atX, atY, closed, member => by
    obtain ⟨first, atFirst, rfl⟩ := open_events_first left openFirst passiveFirst 0 x atX e member isOpen
    obtain ⟨y', atY', -, -, same⟩ :=
      align_same left right cleanReopen cleanListen atX (proto_ne_nil_of_ended closed)
    rw [atY] at atY'
    obtain rfl := Option.some.inj atY'
    have carriedX := (first_of_recReads left atX).2
    have carriedY := (first_of_recReads right atY).2
    have ownY : y.own ≠ [] := by
      intro empty
      have : pevs y = [] := by simp [pevs, empty, entries, proj]
      rw [this] at same
      exact proto_ne_nil_of_ended closed (by rw [proto_eq_carried_append_pevs, carriedX, ← same]; rfl)
    obtain ⟨o, rest, own⟩ := List.exists_cons_of_ne_nil ownY
    have flat := right.2.2.2.2.2.1
    obtain ⟨more, eq⟩ : ∃ more, ys = y :: more := by
      cases ys with
      | nil => cases atY
      | cons a more => simp only [List.getElem?_cons_zero, Option.some.injEq] at atY; exact ⟨more, by rw [atY]⟩
    have head : o = first.ev := by
      have at₀ := congrArg (·[0]?) flat
      simp only [eq, List.map_cons, List.flatten_cons, own, List.cons_append, List.getElem?_cons_zero,
        List.getElem?_map, atFirst, Option.map_some, Option.some.injEq] at at₀
      exact at₀.symm
    refine ⟨[o], rest, by unfold Conn.log; rw [carriedY, own]; rfl, ?_, by rw [head]; exact List.mem_cons_self⟩
    rw [head]
    cases hev : first.ev with
    | entry en =>
      rw [hev] at isOpen
      cases en with
      | user t c => cases c <;> first | rfl | simp [Ev.isOpen] at isOpen
      | _ => simp [Ev.isOpen] at isOpen
    | _ => rw [hev] at isOpen; simp [Ev.isOpen] at isOpen
  | k + 1, x, y, atX, atY, closed, member => by
    have inside := (List.getElem?_eq_some_iff.mp atX).1
    have atP : xs[k]? = some xs[k] := List.getElem?_eq_getElem (by omega)
    have closedP := ended_of_lt_pred left.2.1 atP (by omega)
    obtain ⟨q, atQ, -, -, -⟩ :=
      align_same left right cleanReopen cleanListen atP (proto_ne_nil_of_ended closedP)
    have inCarried : e ∈ x.carried := by
      rcases List.mem_append.mp member with h | h
      · exact h
      · have := no_open_in_later_own left openFirst passiveFirst atX (by omega) e h
        rw [isOpen] at this; cases this
    obtain ⟨next, inP⟩ := open_carried left atP atX isOpen inCarried
    have front := open_inFront left right cleanReopen cleanListen back openFirst passiveFirst isOpen
      k xs[k] q atP atQ closedP inP
    obtain ⟨w, atW, -, quiet, keeps⟩ := listen_next left right cleanReopen cleanListen back atP atQ closedP next
    rw [atY] at atW
    obtain rfl := Option.some.inj atW
    exact ⟨y.carried, y.own, rfl, quiet, keeps e front⟩

end Uniq
end HostCalls
end TcpProtoSpec
