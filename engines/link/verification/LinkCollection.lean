import LinkEngineSpec

/-! RFC 4861 section 5.3 cache collection under storage pressure. -/

namespace LinkCollection

open LinkEngineSpec

theorem admitted_when_room (s : State) (a : Action) (c : Choices)
    (outputs : roomOut s a c) (rows : roomRows s a c) :
    step s a c = effects s a c := by
  cases a <;> simp only [step]
  all_goals exact ite_eq_left ⟨rows, outputs⟩

theorem full_refusal (s : State) (a : Action) (c : Choices)
    (peer : a.trusted = false) (outputs : roomOut s a c) (rows : ¬roomRows s a c) :
    step s a c = (some .full, s) := by
  cases a <;> simp_all [step, Action.trusted, roomOut, roomRows]

theorem oldestBy_member {α : Type} (key : α → Nat) (rows : List α) (row : α)
    (selected : oldestBy key rows = some row) : row ∈ rows := by
  induction rows with
  | nil => simp [oldestBy] at selected
  | cons head rest ih =>
    simp only [oldestBy] at selected
    cases found : oldestBy key rest with
    | none => simp only [found, Option.some.injEq] at selected; simp [← selected]
    | some old =>
      simp only [found, Option.some.injEq] at selected
      split at selected
      · simp [← selected]
      · exact List.mem_cons_of_mem _ (ih (by simpa [← selected] using found))

theorem oldestBy_minimum {α : Type} (key : α → Nat) (rows : List α) (row : α)
    (selected : oldestBy key rows = some row) :
    ∀ other ∈ rows, key row ≤ key other := by
  induction rows generalizing row with
  | nil => simp [oldestBy] at selected
  | cons head rest ih =>
    simp only [oldestBy] at selected
    cases found : oldestBy key rest with
    | none =>
      have empty : rest = [] := by
        cases rest with
        | nil => rfl
        | cons x xs => simp [oldestBy] at found; split at found <;> simp_all
      subst rest
      simp_all
    | some old =>
      have minimal := ih old found
      simp only [found, Option.some.injEq] at selected
      split at selected
      · rename_i earlier
        subst row
        intro other member
        rcases List.mem_cons.mp member with rfl | member
        · exact Nat.le_refl _
        · exact earlier.trans (minimal other member)
      · rename_i later
        subst row
        intro other member
        rcases List.mem_cons.mp member with rfl | member
        · omega
        · exact minimal other member

theorem collectible_member (s : State) (n : Neighbor)
    (member : n ∈ collectibleNeighbors s) :
    n ∈ s.neighbors ∧ n.queue = [] ∧
      (n.nud = .stale ∨ n.nud = .reachable) ∧ neighborIdle s n = true := by
  unfold collectibleNeighbors at member
  dsimp only at member
  split at member
  all_goals
    simp only [List.mem_filter] at member
    rcases member with ⟨member, allowed⟩
    try simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true,
      beq_iff_eq] at member
    try simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true,
      beq_iff_eq] at allowed
    first
    | exact ⟨member, allowed.1.1, allowed.1.2, allowed.2⟩
    | exact ⟨member.1, member.2.1.1, member.2.1.2, member.2.2⟩

/-- Within the router preference class, a used row cannot be selected
while a never-used eligible row remains. Time zero is a real use. -/
theorem neverUsed_first (s : State) (selected unused : Neighbor)
    (chosen : oldestBy (fun n : Neighbor => n.lastUsed.map (· + 1) |>.getD 0)
      (collectibleNeighbors s) = some selected)
    (candidate : unused ∈ collectibleNeighbors s) (never : unused.lastUsed = none) :
    selected.lastUsed = none := by
  have minimal := oldestBy_minimum _ _ selected chosen unused candidate
  rw [never] at minimal
  cases used : selected.lastUsed with
  | none => rfl
  | some time => simp [used] at minimal

/-- Collecting a neighbor is not neighbor failure: destination mappings
survive, and NS, NA and ARP cooldown histories stay intact. -/
theorem collectNeighbor_keeps_routes (s : State) (address : Ip6) :
    (collectNeighbor s address).destinations = s.destinations ∧
    (collectNeighbor s address).lastNs = s.lastNs ∧
    (collectNeighbor s address).lastNa = s.lastNa ∧
    (collectNeighbor s address).lastArp = s.lastArp := by
  unfold collectNeighbor
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem collectOne_frame (s : State) :
    (collectOne s).config = s.config ∧ (collectOne s).now = s.now ∧
    (collectOne s).out = s.out ∧ (collectOne s).lastArp = s.lastArp ∧
    (collectOne s).lastNs = s.lastNs ∧ (collectOne s).lastNa = s.lastNa := by
  unfold collectOne
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem collectOne_neighbors (s : State) : (collectOne s).neighbors ⊆ s.neighbors := by
  unfold collectOne
  split
  · intro n member
    exact (List.mem_filter.mp member).1
  · dsimp only
    split
    · exact fun _ h => h
    · split <;> exact fun _ h => h

/-- Active resolution, probing, retained packets and recently used rows
survive every pressure collection, even for arbitrary input records. -/
theorem collectOne_protected (s : State) (n : Neighbor) (member : n ∈ s.neighbors)
    (active : n.queue ≠ [] ∨ (n.nud ≠ .stale ∧ n.nud ≠ .reachable) ∨
      neighborIdle s n = false) : n ∈ (collectOne s).neighbors := by
  unfold collectOne
  split
  · rename_i victim chosen
    have safe := collectible_member s victim (oldestBy_member _ _ victim chosen)
    apply List.mem_filter.mpr
    refine ⟨member, ?_⟩
    have different : n ≠ victim := by
      intro same
      subst victim
      rcases active with queue | nud | idle
      · exact queue safe.2.1
      · exact safe.2.2.1.elim nud.1 nud.2
      · rw [idle] at safe
        cases safe.2.2.2
    simpa only [bne_iff_ne] using different
  · dsimp only
    split
    · exact member
    · split <;> exact member

theorem collectFor_frame (fuel : Nat) (s : State) (a : Action) (c : Choices) :
    (collectFor fuel s a c).config = s.config ∧
    (collectFor fuel s a c).out = s.out ∧
    (collectFor fuel s a c).lastArp = s.lastArp ∧
    (collectFor fuel s a c).lastNs = s.lastNs ∧
    (collectFor fuel s a c).lastNa = s.lastNa := by
  induction fuel generalizing s with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ fuel ih =>
    simp only [collectFor]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨config, _, output, arp, ns, na⟩ := collectOne_frame s
      obtain ⟨config', output', arp', ns', na'⟩ := ih (collectOne s)
      exact ⟨config'.trans config, output'.trans output, arp'.trans arp,
        ns'.trans ns, na'.trans na⟩

#print axioms collectNeighbor_keeps_routes
#print axioms oldestBy_minimum
#print axioms neverUsed_first
#print axioms collectOne_protected
#print axioms collectFor_frame
#print axioms admitted_when_room
#print axioms full_refusal

namespace Examples

def config : Config := { LinkEngineSpec.Examples.config with workCapacity := 13 }
def start : State := initial config LinkEngineSpec.Examples.choices
def first : ArpPacket := LinkEngineSpec.Examples.reply
def second : ArpPacket := { first with spa := [203, 0, 113, 20] }
def learned : State := receiveArp start first
def replaced : State := receiveArp start second

/-- A new passive sender fits by collecting the prior passive sender;
without collection its complete receive effects exceed available work. -/
theorem pressure_receive :
    workReserve (receiveArp learned second) > learned.config.workCapacity ∧
    step learned (.arp second) LinkEngineSpec.Examples.choices = (none, replaced) ∧
    replaced.arp.length = 1 := by decide

theorem pressure_run : Run start [.arp first, .arp second] [none, none] replaced :=
  .cons ⟨LinkEngineSpec.Examples.choices, by decide⟩
    (.cons ⟨LinkEngineSpec.Examples.choices, pressure_receive.2.1⟩ (.nil _))

/-- With no eligible cache row, admission leaves the whole frame with
its caller and reports storage fullness separately from output pressure. -/
theorem full_keeps_frame :
    let s := initial { config with workCapacity := 11 } LinkEngineSpec.Examples.choices
    step s (.arp first) LinkEngineSpec.Examples.choices = (some .full, s) := by decide

def routerChoices : Choices := ⟨fun _ maximum =>
  ⟨if maximum = 0 then 0 else 1, by split <;> omega⟩⟩
def routerConfig : Config := { config with workCapacity := 23, routerCapacity := 2 }
def routerStart : State := initial routerConfig routerChoices
def routerMessage : NdMessage :=
  ⟨.ra none false false 120 none none, [.sourceLinkAddr Link.Examples.yMac.toList]⟩
def routerIp (suffix : UInt8) : IpFields :=
  ⟨#v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, suffix],
    Link.Nd.allNodes, 255, [], 0, none⟩
def firstRouter : State := receiveNd routerStart (routerIp 2) routerMessage false routerChoices
def twoRouters : State := receiveNd firstRouter (routerIp 3) routerMessage false routerChoices
def thirdRouter : State := (step twoRouters (.nd (routerIp 4) routerMessage false) routerChoices).2

/-- Default-router churn collects the old passive neighbor row rather
than accumulating one neighbor for every formerly admitted router. -/
theorem router_churn :
    workReserve (receiveNd twoRouters (routerIp 4) routerMessage false routerChoices) >
      twoRouters.config.workCapacity ∧
    (step twoRouters (.nd (routerIp 4) routerMessage false) routerChoices).1 = none ∧
    thirdRouter.neighbors.length = 2 ∧ thirdRouter.routers.length = 2 := by decide

theorem router_churn_run : Run routerStart
    [.nd (routerIp 2) routerMessage false, .nd (routerIp 3) routerMessage false,
      .nd (routerIp 4) routerMessage false] [none, none, none] thirdRouter := by
  apply Admission.Run.cons (s' := firstRouter) ⟨routerChoices, by decide⟩
  apply Admission.Run.cons (s' := twoRouters) ⟨routerChoices, by decide⟩
  exact .cons ⟨routerChoices, by decide⟩ (.nil _)

#print axioms pressure_run
#print axioms router_churn
#print axioms router_churn_run

end Examples

end LinkCollection
