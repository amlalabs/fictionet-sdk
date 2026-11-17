import DhcpEngineSpec.Behavior

namespace DhcpEngineSpec.History

open Dhcp

/-- The old frame clause required keeping all other records, including
released and expired history. -/
def RetainsEveryOtherBinding (key : ClientKey) (db db' : ServerDb) : Prop :=
  ∀ other, other ≠ key → db'.binding other = db.binding other

/-- A bound counts every stored peer identity, including closed history. -/
def BindingCapacity (capacity : Nat) (db : ServerDb) : Prop :=
  ∀ keys : List ClientKey, keys.Nodup →
    (∀ key ∈ keys, (db.binding key).isSome) → keys.length ≤ capacity

/-- At capacity, allocating to a fresh identity conflicts with the old
requirement to retain every other client's record. This holds regardless
of how the engine represents its state or chooses an address. -/
theorem old_history_conflicts_with_capacity (capacity : Nat)
    (db db' : ServerDb) (keys : List ClientKey) (fresh : ClientKey)
    (hnodup : keys.Nodup) (hlength : keys.length = capacity)
    (hfresh : fresh ∉ keys) (hprior : ∀ key ∈ keys, (db.binding key).isSome)
    (hnew : (db'.binding fresh).isSome)
    (hframe : RetainsEveryOtherBinding fresh db db') :
    ¬ BindingCapacity capacity db' := by
  intro hcapacity
  have hd : (fresh :: keys).Nodup := List.nodup_cons.mpr ⟨hfresh, hnodup⟩
  have hp : ∀ key ∈ fresh :: keys, (db'.binding key).isSome := by
    intro key hkey
    rcases List.mem_cons.mp hkey with rfl | hkey
    · exact hnew
    · have hneq : key ≠ fresh := by
        intro heq
        exact hfresh (heq ▸ hkey)
      rw [hframe key hneq]
      exact hprior key hkey
  have bound := hcapacity (fresh :: keys) hd hp
  simp only [List.length_cons, hlength] at bound
  omega

/-- The corrected frame clause still preserves every other active lease. -/
theorem acknowledge_preserves_active {cfg : ServerConfig}
    {db db' : ServerDb} {now : Nat} {iface : IPv4} {req reply : Message}
    (h : AckCommits cfg db db' now iface req reply)
    {other : ClientKey} (hother : other ≠ cfg.key req iface) {binding : Binding}
    (hactive : db.active now other = some binding) :
    db'.binding other = db.binding other := by
  rcases h.2.2.2 other hother with heq | ⟨hclosed, _⟩
  · exact heq
  · rw [hactive] at hclosed
    cases hclosed

theorem acknowledge_rejects_active_eviction {cfg : ServerConfig}
    {db db' : ServerDb} {now : Nat} {iface : IPv4} {req reply : Message}
    {other : ClientKey} (hother : other ≠ cfg.key req iface) {binding : Binding}
    (hactive : db.active now other = some binding) (hremoved : db'.binding other = none) :
    ¬ AckCommits cfg db db' now iface req reply := by
  intro h
  have heq := acknowledge_preserves_active h hother hactive
  rw [hremoved] at heq
  have : db.binding other = none := heq.symm
  simp [ServerDb.active, this] at hactive

private def closed : Binding := ⟨0xc000020a, some 3600, some 1800, some 3150,
  fun _ => none, true⟩

private def oldKey : ClientKey := .clientId [1, 1]
private def newKey : ClientKey := .clientId [1, 2]

private def before : ServerDb :=
  ⟨fun key => if key = oldKey then some closed else none, fun _ => False, fun _ => none⟩

private def after : ServerDb :=
  ⟨fun key => if key = newKey then some { closed with released := false } else none,
    fun _ => False, fun _ => none⟩

/-- Reusing the sole address drops one released record and installs a
fresh client's binding. The corrected clause permits precisely that
closed eviction, while the old preservation clause rejects it. -/
theorem closed_history_eviction :
    (∀ other, other ≠ newKey → after.binding other = before.binding other ∨
      (before.active 0 other = none ∧ after.binding other = none)) ∧
    ¬ RetainsEveryOtherBinding newKey before after := by
  constructor
  · intro other hnew
    by_cases hold : other = oldKey
    · subst other
      right
      constructor
      · simp [ServerDb.active, before, closed]
      · simp [after, hnew]
    · left
      simp [after, before, hnew, hold]
  · intro h
    have hp := h oldKey (by decide)
    simp [after, before, oldKey, newKey] at hp

#print axioms old_history_conflicts_with_capacity
#print axioms acknowledge_preserves_active
#print axioms acknowledge_rejects_active_eviction
#print axioms closed_history_eviction

end DhcpEngineSpec.History
