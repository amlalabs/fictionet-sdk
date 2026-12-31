import TcpLayer.Lemmas.Late.EventsBefore
import TcpLayer.Lemmas.Late.Fronts

/-! # The log of a connection after the first part of its record's events

`xs` reads a record's events `tl₁` and `ys` reads `tl₁ ++ tl₂`. The two last connections may count the first of their
entries differently. Those start no timer and send no text (`front_of_other`), and one tail follows them in both logs
(`log_before`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerReceiveGives

set_option autoImplicit false

namespace TcpLayerLate

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl tl' tl₁ tl₂ : List (Tagged M)} {xs ys zs ws : List (Inc M)}
  {s s' s₁ s₂ : Inc M → Nat → List (Option Bool)} {h h' h₁ h₂ : Inc M → Bool}

/-- What a reading counts to the connections before its place `k`, and another reading to the one at `k`, has no SEND. -/
private theorem moved_no_send (reads : RecReads cfgOf secret tolPpm cfg tl zs s h) (stays : Stays tl)
    (clean : AllListenStartClean zs) {k : Nat} (inside : k < zs.length) {before m : List (Ev M)}
    (more : ((zs.take k).map fun z => z.own).flatten = before ++ m) (quiet : proj (entries m) = []) :
    (k = 0 → m = []) ∧ ∀ t d u p, Entry.user t (.send d u p) ∉ entries m := by
  cases k with
  | zero =>
    obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp more.symm
    exact ⟨fun _ => rfl, fun _ _ _ _ member => nomatch member⟩
  | succ k =>
    have at_ : zs[k]? = some zs[k] := List.getElem?_eq_getElem (by omega)
    have over := ended_of_lt_pred reads.2.1 at_ inside
    exact ⟨nofun, tail_no_send reads at_ over
      (pevs_ne_nil reads at_ over fun _ => carried_quiet reads stays clean at_) more quiet⟩

/-- Before its first protocol event a connection has no record of the timer, and what it took over has no text. -/
private theorem quiet_front (reads : RecReads cfgOf secret tolPpm cfg tl zs s h) (stays : Stays tl)
    (clean : AllListenStartClean zs) (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    (noPassiveIcmp : ActiveNoPassiveIcmp tl) (timer : TimerOpen tl) {k : Nat} {z : Inc M} (at_ : zs[k]? = some z)
    {m rest : List (Ev M)} (own : z.own = m ++ rest) (quiet : proj (entries m) = [])
    (moved : (k = 0 → m = []) ∧ ∀ t d u p, Entry.user t (.send d u p) ∉ entries m) :
    Front (entries (z.carried ++ m)) ∧ sendStream (entries (z.carried ++ m)) = [] := by
  obtain ⟨first, noSend⟩ := moved
  cases k with
  | zero =>
    rw [(first_of_recReads reads at_).2, first rfl]
    exact ⟨.mk (fun _ member => nomatch member) (.inl rfl), rfl⟩
  | succ k =>
    have carried := carried_quiet reads stays clean at_
    have whole : z.log = (z.carried ++ m) ++ rest := by unfold Conn.log; rw [own, List.append_assoc]
    have new : z.start ≠ .reopened := fun again => by
      rcases carried_events reads clean at_ with ⟨fresh, -⟩ | ⟨-, _, -, one⟩
      · rw [again] at fresh; rcases fresh with h | h <;> cases h
      · rw [carried] at one; cases one
    refine ⟨⟨entries_no_timer (fun e member => ?_) fun e member =>
      rebuilt_segment_of_reads reads at_ (whole ▸ List.mem_append_left _ member), .inl ?_⟩, ?_⟩
    · rcases List.mem_append.mp member with before | inside
      · exact carried_no_timer reads clean openFirst passiveFirst noPassiveIcmp timer _ z at_ e before
      · obtain ⟨a, b, split⟩ := List.append_of_mem inside
        refine no_timer_in_front reads clean timer at_ new (front := a) (rest := b ++ rest)
          (by rw [own, split]; simp) ?_
        rw [split, entries_append, proj_append] at quiet
        exact .of_nil (List.append_eq_nil_iff.mp quiet).1
    · rw [entries_append, proj_append, carried, quiet]; rfl
    · by_cases fresh : z.start = .fresh
      · rw [carried_nil_of_fresh reads at_ fresh]
        exact sendStream_nil noSend
      have sends := (calls_past_front reads openFirst passiveFirst noPassiveIcmp at_ fresh (fun _ => carried) own quiet
        noSend).1
      rw [whole, entries_append, SendStream.sendStream_append] at sends
      exact List.append_cancel_right (sends.trans (List.nil_append _).symm)

/-- The same of the connection `c` at the place that the last of `xs` has, when `tl₁` ends in it. -/
theorem log_before_at (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂)
    (stays₁ : Stays tl₁) (stays : Stays (tl₁ ++ tl₂))
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) (cleanRight : AllListenStartClean ys)
    (openFirst₁ : OpenFirst tl₁) (openFirst : OpenFirst (tl₁ ++ tl₂))
    (passiveFirst₁ : PassiveFirst tl₁) (passiveFirst : PassiveFirst (tl₁ ++ tl₂))
    (noPassiveIcmp₁ : ActiveNoPassiveIcmp tl₁) (noPassiveIcmp : ActiveNoPassiveIcmp (tl₁ ++ tl₂))
    (timer₁ : TimerOpen tl₁) (timer : TimerOpen (tl₁ ++ tl₂))
    {c₀ c : Inc M} {k i : Nat} (last₀ : xs.getLast? = some c₀) (size : xs.length = k + 1) (atC : ys[k]? = some c)
    (taken : tl₁.map Tagged.ev = ((ys.take k).map fun z => z.own).flatten ++ c.own.take i) :
    ∃ front₁ front₂ tail, c₀.log = front₁ ++ tail ∧ c.carried ++ c.own.take i = front₂ ++ tail ∧
      (Front (entries front₁) ∧ sendStream (entries front₁) = []) ∧
      (Front (entries front₂) ∧ sendStream (entries front₂) = []) ∧
      ∀ j, j ≤ i → c.carried ++ c.own.take j <+: front₂ ∨
        ∃ q, c.carried ++ c.own.take j = front₂ ++ tail.take q ∧
          current xs (((ys.take k).map fun z => z.own).flatten.length + j) = some (c₀, front₁ ++ tail.take q) := by
  obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp last₀
  obtain rfl : init.length = k := by simpa using size
  have at₀ : (init ++ [c₀])[init.length]? = some c₀ := by simp
  have fronts := front_events one two cleanReopen cleanListen init.length (by simp)
  rw [← proj_entries_flatten, ← proj_entries_flatten] at fronts
  have own : ((init.map fun z => z.own).flatten) ++ c₀.own = ((ys.take init.length).map fun z => z.own).flatten ++ c.own.take i := by
    rw [← taken, one.2.2.2.2.2.1]; simp
  have left {m rest} := quiet_front (m := m) (rest := rest) one stays₁ cleanListen openFirst₁ passiveFirst₁ noPassiveIcmp₁ timer₁ at₀
  have right {m rest} := quiet_front (m := m) (rest := rest) two stays cleanRight openFirst passiveFirst noPassiveIcmp timer atC
  have movedX {before m} := moved_no_send one stays₁ cleanListen (k := init.length) (by simp) (before := before) (m := m)
  have movedY {before m} := moved_no_send two stays cleanRight (List.getElem?_eq_some_iff.mp atC).1 (before := before)
    (m := m)
  rw [List.take_left' rfl] at fronts movedX
  generalize ((ys.take init.length).map fun z => z.own).flatten = front at *
  have none_ : (init.length = 0 → ([] : List (Ev M)) = []) ∧
      ∀ t d u p, Entry.user t (.send d u p) ∉ entries ([] : List (Ev M)) :=
    ⟨fun _ => rfl, fun _ _ _ _ member => nomatch member⟩
  rcases List.append_eq_append_iff.mp own with ⟨m, more, taken⟩ | ⟨m, more, taken⟩
  · -- `xs` counts `m` to the last connection.
    have quiet : proj (entries m) = [] := by
      rw [more, entries_append, proj_append] at fronts
      exact List.append_cancel_left (fronts.symm.trans (List.append_nil _).symm)
    refine ⟨c₀.carried ++ m, c.carried, c.own.take i, by rw [List.append_assoc, ← taken]; rfl, rfl,
      left taken quiet (movedY more quiet), by simpa using right (m := []) rfl rfl none_, fun j within => .inr ⟨j, ?_, ?_⟩⟩
    · rw [List.take_take, Nat.min_eq_left within]
    · rw [more, List.length_append, Nat.add_assoc, current_in_last, taken, List.take_length_add_append, List.append_assoc]
  · -- `ys` counts `m` to the last connection.
    have quiet : proj (entries m) = [] := by
      rw [more, entries_append, proj_append] at fronts
      exact List.append_cancel_left (fronts.trans (List.append_nil _).symm)
    have ownC : c.own = m ++ (c₀.own ++ c.own.drop i) := by
      rw [← List.append_assoc, ← taken, List.take_append_drop]
    refine ⟨c₀.carried, c.carried ++ m, c₀.own, rfl, by rw [taken, List.append_assoc],
      by simpa using left (m := []) rfl rfl none_, right ownC quiet (movedX more quiet), fun j within => ?_⟩
    have part : c.own.take j = (m ++ c₀.own).take j := by
      rw [← taken, List.take_take, Nat.min_eq_left within]
    rcases Nat.le_total j m.length with early | late
    · exact .inl (by
        rw [part, List.take_append_of_le_length early]
        exact (List.prefix_append_right_inj _).mpr (List.take_prefix _ _))
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le late
      refine .inr ⟨q, by rw [part, List.take_length_add_append, List.append_assoc], ?_⟩
      rw [← Nat.add_assoc, ← List.length_append, ← more, current_in_last]

theorem log_before (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂)
    (stays₁ : Stays tl₁) (stays : Stays (tl₁ ++ tl₂))
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) (cleanRight : AllListenStartClean ys)
    (openFirst₁ : OpenFirst tl₁) (openFirst : OpenFirst (tl₁ ++ tl₂))
    (passiveFirst₁ : PassiveFirst tl₁) (passiveFirst : PassiveFirst (tl₁ ++ tl₂))
    (noPassiveIcmp₁ : ActiveNoPassiveIcmp tl₁) (noPassiveIcmp : ActiveNoPassiveIcmp (tl₁ ++ tl₂))
    (timer₁ : TimerOpen tl₁) (timer : TimerOpen (tl₁ ++ tl₂))
    {c₀ c : Inc M} {before : List (Ev M)} (last₀ : xs.getLast? = some c₀) (last : ys.getLast? = some c)
    (size : xs.length = ys.length) (live : ended c.proto = false)
    (now_ : current ys tl₁.length = some (c, before)) :
    ∃ front₁ front₂ tail, c₀.log = front₁ ++ tail ∧ before = front₂ ++ tail ∧
      (Front (entries front₁) ∧ sendStream (entries front₁) = []) ∧
      (Front (entries front₂) ∧ sendStream (entries front₂) = []) ∧
      ∀ n b, n ≤ tl₁.length → current ys n = some (c, b) → b <+: front₂ ∨
        ∃ i, b = front₂ ++ tail.take i ∧ current xs n = some (c₀, front₁ ++ tail.take i) := by
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨i, long, rfl⟩ := current_of_live two.2.1 live now_
  have same : (front ++ [c]).take front.length = front := List.take_left' rfl
  have taken : tl₁.map Tagged.ev = (front.map fun z => z.own).flatten ++ c.own.take i := by
    have := congrArg (List.take tl₁.length) two.2.2.2.2.2.1
    rw [List.map_append, List.take_left' (List.length_map _), long, List.map_append, List.flatten_append,
      List.take_length_add_append] at this
    simpa using this
  obtain ⟨front₁, front₂, tail, log, own, left, right, reads⟩ := log_before_at one two stays₁ stays cleanReopen cleanListen
    cleanRight openFirst₁ openFirst passiveFirst₁ passiveFirst noPassiveIcmp₁ noPassiveIcmp timer₁ timer last₀
    (k := front.length) (by simpa using size) (by simp) (same.symm ▸ taken)
  refine ⟨front₁, front₂, tail, log, own, left, right, fun n b less at_ => ?_⟩
  obtain ⟨j, rfl, rfl⟩ := current_of_live two.2.1 live at_
  simpa only [same] using reads j (by omega)

end TcpLayerLate
