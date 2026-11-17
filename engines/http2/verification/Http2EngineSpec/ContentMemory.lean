import Http2EngineSpec.StorageMemory

namespace Http2Spec.Interface.ContentMemory

/-- Content rows contain bytes on established identifiers; empty rows are
    removed by the authoritative store, rather than retaining update history. -/
def Within (s : State) : Prop :=
  Records.Within (max s.engine.localHigh s.engine.remoteHigh) s.content

theorem Within.same {before after : State} (within : Within before)
    (content : after.content = before.content)
    (localHigh : after.engine.localHigh = before.engine.localHigh)
    (remoteHigh : after.engine.remoteHigh = before.engine.remoteHigh) : Within after := by
  unfold Within
  rw [content, localHigh, remoteHigh]
  exact within

/-- Every physical retained content octet, independent of high-water marks. -/
def retained (s : State) : Nat := match s.content with
  | .arbitrary _ => 0
  | .finite rows => (rows.keys.map fun id => (rows.getD id default).length).sum

/-- The actual buffered-content operation keeps finite established support.
    Positive new DATA must have advanced a real stream's receive counter;
    delivery and failure only remove bytes. -/
theorem contentAfter_within (s : State) (input : Input) (next : Connection)
    (within : Within s)
    (marks : max s.engine.localHigh s.engine.remoteHigh ≤ max next.localHigh next.remoteHigh)
    (streams : Records.Within (max next.localHigh next.remoteHigh) next.streams) :
    Records.Within (max next.localHigh next.remoteHigh) (contentAfter s input next) := by
  have previous : Records.Within (max s.engine.localHigh s.engine.remoteHigh) s.content := within
  have raised := previous.raise marks
  unfold contentAfter
  apply Records.Within.change
  cases input <;> try dsimp only
  case receive frame decoded =>
    cases frame <;> try dsimp only
    case data id last padding bytes =>
      split
      · rename_i transferred
        apply previous.put marks id (s.content id ++ bytes)
        intro nonempty
        by_cases old : s.content id = default
        · have positive : 0 < bytes.length := by
            cases bytes with
            | nil => exact False.elim (nonempty (by simpa only [List.append_nil] using old))
            | cons head tail => simp
          simp only [Bool.and_eq_true, beq_iff_eq] at transferred
          have received : 0 < (next.streams id).received := by omega
          have record : next.streams id ≠ default := by
            intro empty
            rw [empty] at received
            change 0 < 0 at received
            omega
          exact streams.nondefault_bound id record
        · exact (previous.nondefault_bound id old).trans marks
      · exact raised
    all_goals exact raised
  case deliver id count =>
    split
    · apply previous.put marks id ((s.content id).drop count)
      intro nonempty
      have old : s.content id ≠ default := by
        intro empty
        apply nonempty
        rw [empty]
        change ([] : Bytes).drop count = []
        simp
      exact (previous.nondefault_bound id old).trans marks
    · exact raised
  all_goals exact raised

theorem content_bytes_exact (s : State) (within : Within s) : contentBytes s = retained s := by
  cases stored : s.content with
  | arbitrary read => simp [Within, stored, Records.Within] at within
  | finite rows =>
    unfold Within at within
    rw [stored] at within
    have keys : rows.keys.filter (· ≤ max s.engine.localHigh s.engine.remoteHigh) = rows.keys :=
      List.filter_eq_self.mpr (fun id member => by simpa using (within id member).1)
    simp only [contentBytes, retained, stored, Records.keys, Records.get, keys]

/-- A nonempty byte row costs at least one octet. Thus the existing receive
    reservation also bounds every physical content-table row once support is
    established; no scalar identifier range is charged as allocated memory. -/
theorem rows_le_bytes (s : State) (within : Within s) : s.content.slots ≤ contentBytes s := by
  have positive : ∀ id ∈ s.content.keys (max s.engine.localHigh s.engine.remoteHigh),
      0 < (s.content id).length := by
    cases stored : s.content with
    | arbitrary read => simp [Within, stored, Records.Within] at within
    | finite rows =>
      unfold Within at within
      rw [stored] at within
      intro id member
      have inRows := (List.mem_filter.mp member).1
      have nonempty := (within id inRows).2
      change rows.getD id default ≠ ([] : Bytes) at nonempty
      change 0 < (rows.getD id default).length
      cases bytes : rows.getD id default <;> simp_all
  have count (ids : List Nat) (pos : ∀ id ∈ ids, 0 < (s.content id).length) :
      ids.length ≤ (ids.map fun id => (s.content id).length).sum := by
    induction ids with
    | nil => rfl
    | cons id ids ih =>
      have head := pos id (by simp)
      have tail := ih (fun next member => pos next (by simp [member]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have bound := count _ positive
  rw [Records.keys_length within] at bound
  exact bound

#print axioms content_bytes_exact
#print axioms rows_le_bytes
#print axioms contentAfter_within

end Http2Spec.Interface.ContentMemory
