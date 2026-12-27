import TcpLayer.Lemmas.ReceiveGives.NoReopen

/-! # The logs of a record whose connections no arrival reopens

* `log_told`: where no arrival reopens a connection (`Stays`), no log starts reopened, and what is in a log is an event
  of the record.
* `told_later`: an entry of a log is in a log of any reading of a longer log of the record.
* `next_start`: a log goes on afresh or in LISTEN. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl tl' : List (Tagged M)} {zs ys : List (Inc M)}
  {s s' : Inc M → Nat → List (Option Bool)} {h₀ h₁ : Inc M → Bool}

theorem mem_entries {e : Entry M} {l : List (Ev M)} : e ∈ entries l ↔ ∃ v ∈ l, e ∈ entries [v] := by
  induction l with
  | nil => simp [entries]
  | cons v l ih => rw [← List.singleton_append, entries_append, List.mem_append, ih]; simp

private theorem next_not_reopened (stays : Stays tl) {z : Inc M} (told : ∀ v ∈ z.log, v ∈ tl.map Tagged.ev)
    {b : Option (Conn M)} : nextStart z.toConn b ≠ .reopened := fun next => by
  obtain ⟨x, last, reopens⟩ := nextStart_reopened _ _ next
  obtain ⟨e, member, is⟩ := List.mem_filterMap.mp (List.mem_of_getLast? last)
  obtain ⟨v, inside, of_⟩ := mem_entries.mp member
  exact stays x (List.mem_filterMap.mpr ⟨e, mem_entries.mpr ⟨v, told v inside, of_⟩, is⟩) reopens

theorem log_told (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (stays : Stays tl) :
    ∀ (k : Nat) (z : Inc M), zs[k]? = some z → z.start.isReopened = false ∧ ∀ v ∈ z.log, v ∈ tl.map Tagged.ev := by
  intro k
  induction k with
  | zero =>
    intro z atZ
    obtain ⟨fresh, nothing⟩ := first_of_recReads reads atZ
    refine ⟨by rw [fresh]; rfl, fun v inside => ?_⟩
    unfold Conn.log at inside
    rw [nothing, List.nil_append] at inside
    exact owned atZ v inside
  | succ k ih =>
    intro z atZ
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    have atY : zs[k]? = some zs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨-, told⟩ := ih _ atY
    obtain ⟨b, ⟨-, how, carried⟩, -, -⟩ := follows_at none zs k _ z reads.2.1 atY atZ
    have old (inCarried : ∀ v ∈ z.carried, v ∈ tl.map Tagged.ev) : ∀ v ∈ z.log, v ∈ tl.map Tagged.ev :=
      fun v inside => (List.mem_append.mp inside).elim (inCarried v) (owned atZ v)
    split at carried
    · next is => exact ⟨by rw [is]; rfl, old (by simp [carried])⟩
    · next is => exact ⟨by rw [is]; rfl, old fun v inside => told v (mem_listenCarried (carried ▸ inside))⟩
    · next is =>
      exact (how.elim (fun next => next_not_reopened stays told (next.symm.trans is)) fun h =>
        nomatch h.2.symm.trans is).elim
    · exact carried.elim
where
  owned {k : Nat} {z : Inc M} (atZ : zs[k]? = some z) (v : Ev M) (inside : v ∈ z.own) : v ∈ tl.map Tagged.ev := by
    rw [reads.2.2.2.2.2.1]
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.mem_of_getElem? atZ), inside⟩

theorem told_later (one : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (two : RecReads cfgOf secret tolPpm cfg (tl ++ tl') ys s' h₁) (stays : Stays tl) {z : Inc M} (inside : z ∈ zs)
    {e : Entry M} (member : e ∈ entries z.log) : ∃ y ∈ ys, e ∈ entries y.log := by
  obtain ⟨k, atZ⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨v, inLog, of_⟩ := mem_entries.mp member
  have told : v ∈ (tl ++ tl').map Tagged.ev := by
    rw [List.map_append]; exact List.mem_append_left _ ((log_told one stays _ _ atZ).2 v inLog)
  rw [two.2.2.2.2.2.1] at told
  obtain ⟨_, ofY, inOwn⟩ := List.mem_flatten.mp told
  obtain ⟨y, inYs, rfl⟩ := List.mem_map.mp ofY
  exact ⟨y, inYs, mem_entries.mpr ⟨v, List.mem_append_right _ inOwn, of_⟩⟩

theorem next_start (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (stays : Stays tl) {k : Nat} {z w : Inc M}
    (atZ : zs[k]? = some z) (atW : zs[k + 1]? = some w) : w.start = .fresh ∨ nextStart z.toConn = .listen := by
  obtain ⟨_, ⟨-, how, -⟩, -, -⟩ := follows_at none _ _ z w reads.2.1 atZ atW
  refine how.elim (fun next => ?_) fun h => .inl h.2
  change w.start = nextStart z.toConn at next
  have start := (log_told reads stays _ _ atW).1
  rw [next] at start ⊢
  unfold nextStart at start ⊢
  grind [Start.isReopened]

end TcpLayerReceiveGives
