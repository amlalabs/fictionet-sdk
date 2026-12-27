import RfcFormTcp.Theorems
import RfcFormTcpUniqProtoAlign

/-! # Two readings of one log cut it at the same places

A connection log with events of its own in one reading is one of every other reading's, with the same
protocol events (`recReads_proto_back`), and what a connection log takes from the log before it holds no
<SYN> of this side (`no_own_syn_carried`). -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## The connection logs of the two readings, place by place -/

private theorem sum_le_of_places {A B : Type} (v : A → Nat) (w : B → Nat) :
    ∀ (xs : List A) (ys : List B),
      (∀ (k : Nat) a, xs[k]? = some a → 0 < v a → ∃ b, ys[k]? = some b ∧ w b = v a) →
      (xs.map v).sum ≤ (ys.map w).sum
  | [], _, _ => Nat.zero_le _
  | a :: xs, [], fits => by
    have head : v a = 0 := by
      rcases Nat.eq_zero_or_pos (v a) with zero | pos
      · exact zero
      · obtain ⟨_, at_, _⟩ := fits 0 a rfl pos
        cases at_
    have rest := sum_le_of_places v w xs ([] : List B) fun k b at_ pos => by
      obtain ⟨_, none_, _⟩ := fits (k + 1) b at_ pos
      cases none_
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at rest ⊢
    omega
  | a :: xs, b :: ys, fits => by
    have head : v a ≤ w b := by
      rcases Nat.eq_zero_or_pos (v a) with zero | pos
      · omega
      · obtain ⟨c, at_, same⟩ := fits 0 a rfl pos
        cases at_
        omega
    have rest := sum_le_of_places v w xs ys fun k c at_ pos => fits (k + 1) c at_ pos
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem le_sum_at {B : Type} (w : B → Nat) :
    ∀ (ys : List B) (k : Nat) (b : B), ys[k]? = some b → w b ≤ (ys.map w).sum
  | _ :: _, 0, _, at_ => by
    cases at_
    simp only [List.map_cons, List.sum_cons]
    omega
  | _ :: ys, k + 1, b, at_ => by
    have := le_sum_at w ys k b at_
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem place_of_equal_sums {A B : Type} (v : A → Nat) (w : B → Nat) :
    ∀ (xs : List A) (ys : List B),
      (∀ (k : Nat) a, xs[k]? = some a → 0 < v a → ∃ b, ys[k]? = some b ∧ w b = v a) →
      (xs.map v).sum = (ys.map w).sum →
      ∀ (k : Nat) b, ys[k]? = some b → 0 < w b → ∃ a, xs[k]? = some a ∧ v a = w b
  | [], ys, _, total, k, b, at_, pos => by
    have := le_sum_at w ys k b at_
    simp only [List.map_nil, List.sum_nil] at total
    omega
  | _ :: _, [], _, _, _, _, at_, _ => by cases at_
  | a :: xs, b :: ys, fits, total, k, c, at_, pos => by
    have head : v a ≤ w b := by
      rcases Nat.eq_zero_or_pos (v a) with zero | pos
      · omega
      · obtain ⟨c, at_, same⟩ := fits 0 a rfl pos
        cases at_
        omega
    have shifted : ∀ (k : Nat) a, xs[k]? = some a → 0 < v a → ∃ b, ys[k]? = some b ∧ w b = v a :=
      fun k c at_ pos => fits (k + 1) c at_ pos
    have rest := sum_le_of_places v w xs ys shifted
    simp only [List.map_cons, List.sum_cons] at total
    cases k with
    | zero =>
      cases at_
      exact ⟨a, rfl, by omega⟩
    | succ k => exact place_of_equal_sums v w xs ys shifted (by omega) k c at_ pos

section Logs

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged Message)} {xs₁ xs₂ xs : List (Inc Message)}
  {s₁ s₂ s : Inc Message → Nat → List (Option Bool)} {h₁ h₂ h : Inc Message → Bool}

private theorem last_of_open (reads : RecReads cfgOf secret tolPpm cfg tl xs s h) {k : Nat}
    {c : Inc Message} (at_ : xs[k]? = some c) (live : ended c.proto = false) :
    xs.getLast? = some c := by
  obtain ⟨within, got⟩ := List.getElem?_eq_some_iff.mp at_
  have nonempty : xs ≠ [] := fun none_ => by simp [none_] at within
  rcases Nat.lt_or_ge (k + 1) xs.length with before | last
  · have member : c ∈ xs.dropLast := by
      refine List.mem_iff_getElem?.mpr ⟨k, ?_⟩
      rw [List.getElem?_dropLast, ite_eq_left (by omega)]
      exact at_
    have linked := reads.2.1
    rw [← List.dropLast_append_getLast nonempty] at linked
    have over := ended_of_mem_init_linked xs.dropLast (xs.getLast nonempty) linked c member
    rw [live] at over
    cases over
  · rw [List.getLast?_eq_getElem?, show xs.length - 1 = k by omega]
    exact at_

private theorem own_events (reads : RecReads cfgOf secret tolPpm cfg tl xs s h) :
    (xs.map fun c => (pevs c).length).sum = (proj (entries (tl.map Tagged.ev))).length := by
  rw [reads.2.2.2.2.2.1, proj_entries_flatten, List.length_flatten, List.map_map]
  rfl

private theorem place_forward (one : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg tl xs₂ s₂ h₂) (reopens : AllReopenClean xs₁)
    (listens : AllListenStartClean xs₁) {k : Nat} {c₁ : Inc Message} (at_ : xs₁[k]? = some c₁)
    (own : 0 < (pevs c₁).length) :
    ∃ c₂, xs₂[k]? = some c₂ ∧ (pevs c₂).length = (pevs c₁).length ∧ ProtoRel c₁.proto c₂.proto := by
  have two' : RecReads cfgOf secret tolPpm cfg (tl ++ []) xs₂ s₂ h₂ := by
    rw [List.append_nil]
    exact two
  rcases recReads_proto_align_at one two' reopens listens k c₁ at_ with
    empty | ⟨c₂, rest, dropped, -, closed, live⟩
  · rw [proto_eq_carried_append_pevs, List.append_eq_nil_iff] at empty
    rw [empty.2] at own
    cases own
  · have at₂ : xs₂[k]? = some c₂ := by
      rw [← List.head?_drop, dropped]
      rfl
    refine ⟨c₂, at₂, ?_⟩
    cases over : ended c₁.proto with
    | true =>
      obtain ⟨rel, same⟩ := closed over
      exact ⟨by rw [same], rel⟩
    | false =>
      obtain ⟨p₂, ext, rel, log, ownEvents, last⟩ := live over
      have nothing : ext = [] := List.eq_nil_iff_forall_not_mem.mpr fun e member =>
        absurd ((last (last_of_open one at_ over)).1 e member) (List.not_mem_nil)
      subst nothing
      rw [List.append_nil] at log ownEvents
      exact ⟨by rw [ownEvents], by rw [log]; exact rel⟩

/-- A connection log of the second reading with events of its own is one of the first reading's. -/
theorem recReads_proto_back (one : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg tl xs₂ s₂ h₂) (reopens : AllReopenClean xs₁)
    (listens : AllListenStartClean xs₁) {c₂ : Inc Message} (member : c₂ ∈ xs₂)
    (own : pevs c₂ ≠ []) : ∃ c₁ ∈ xs₁, ProtoRel c₁.proto c₂.proto := by
  obtain ⟨k, at₂⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨c₁, at₁, same⟩ := place_of_equal_sums (fun c => (pevs c).length) (fun c => (pevs c).length)
    xs₁ xs₂ (fun k c at_ pos => by
      obtain ⟨d, atd, len, _⟩ := place_forward one two reopens listens at_ pos
      exact ⟨d, atd, len⟩)
    ((own_events one).trans (own_events two).symm) k c₂ at₂ (List.length_pos_iff.mpr own)
  obtain ⟨d, atd, _, rel⟩ := place_forward one two reopens listens at₁ (by
    have := List.length_pos_iff.mpr own
    omega)
  rw [at₂] at atd
  cases atd
  exact ⟨c₁, List.mem_of_getElem? at₁, rel⟩

private theorem follows_of_linked {c : Inc Message} :
    ∀ (b : Option (Conn Message)) (xs : List (Inc Message)), Linked b (xs.map Inc.toConn) →
      c ∈ xs.tail → ∃ b' d, Follows b' d c.toConn
  | _, [], _, member => by cases member
  | _, [_], _, member => by cases member
  | b, d :: e :: rest, linked, member => by
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨b, d.toConn, linked.1⟩
    · exact follows_of_linked (some d.toConn) (e :: rest) linked.2 later

private theorem no_own_syn_listenCarried (a : Agreed) (l : List (Ev Message)) :
    ourSyns (proj (entries (listenCarried a l))) = [] := by
  rw [proj_listenCarried, startPrefix_proj_eq_takeWhile]
  generalize proj (entries l) = p
  induction p with
  | nil => rfl
  | cons e rest ih =>
    rw [List.takeWhile_cons]
    refine (apply_ite ourSyns _ _ _).trans (ite_eq_right_iff.mpr fun goes => ?_)
    cases e with
    | sent t =>
      have plain : t.seg.isSyn = false := by simpa using goes
      simp only [ourSyns, txs, List.filterMap_cons, Event.tx?, List.map_cons, List.filter_cons, plain,
        Bool.false_eq_true, ↓reduceIte]
      exact ih
    | _ => exact ih

/-- What a connection log takes from the log before it holds no <SYN> of this side. -/
theorem no_own_syn_carried (reads : RecReads cfgOf secret tolPpm cfg tl xs s h) {c : Inc Message}
    (member : c ∈ xs) : ourSyns (proj (entries c.carried)) = [] := by
  obtain ⟨⟨first, rest, rfl, -, none_⟩, linked, -⟩ := reads
  rcases List.mem_cons.mp member with rfl | later
  · rw [none_]
    rfl
  · obtain ⟨b, d, follows⟩ := follows_of_linked none (first :: rest) linked later
    have carried := follows.2.2
    cases start : c.start with
    | fresh =>
      rw [start] at carried
      rw [show c.carried = [] from carried]
      rfl
    | listen =>
      rw [start] at carried
      rw [show c.carried = listenCarried d.agreed d.log from carried]
      exact no_own_syn_listenCarried _ _
    | reopened =>
      rw [start] at carried
      obtain ⟨_, y, m, -, -, took⟩ := carried
      rw [show c.carried = reopenCarried d.log y m from took, reopenCarried_proj]
      rfl
    | resumed _ =>
      rw [start] at carried
      exact carried.elim

end Logs

end Uniq
end HostCalls
end TcpProtoSpec
