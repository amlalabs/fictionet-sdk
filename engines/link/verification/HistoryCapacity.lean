import Capacity

set_option maxHeartbeats 1000000

/-! Cooldown histories retain one timestamp per key. Their stored rows,
not only the derived reservation sets, fit the runtime work bound. -/

namespace LinkHistoryCapacity

open LinkEngineSpec

def histories (s : State) : List (Bytes × Nat) × List (Ip6 × Nat) × List (Ip6 × Nat) :=
  (s.lastArp, s.lastNs, s.lastNa)

def Unique (s : State) : Prop :=
  (s.lastArp.map Prod.fst).Nodup ∧ (s.lastNs.map Prod.fst).Nodup ∧
    (s.lastNa.map Prod.fst).Nodup

theorem unique_frame {s t : State} (frame : histories t = histories s)
    (old : Unique s) : Unique t := by
  have arp := congrArg Prod.fst frame
  have ns := congrArg (fun h => h.2.1) frame
  have na := congrArg (fun h => h.2.2) frame
  simp only [histories] at arp ns na
  unfold Unique
  rw [arp, ns, na]
  exact old

theorem keys_filter {α : Type} (rows : List (α × Nat)) (keep : α × Nat → Bool)
    (old : (rows.map Prod.fst).Nodup) : ((rows.filter keep).map Prod.fst).Nodup :=
  old.sublist ((List.filter_sublist).map _)

theorem keys_replace {α : Type} [BEq α] [LawfulBEq α]
    (rows : List (α × Nat)) (key : α) (time : Nat)
    (old : (rows.map Prod.fst).Nodup) :
    (((rows.filter fun row => row.1 != key) ++ [(key, time)]).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨keys_filter _ _ old, by simp, ?_⟩
  simp

@[simp] theorem emit_histories (s : State) (o : Output) : histories (emit s o) = histories s := rfl

@[simp] theorem putNeighbor_histories (s : State) (n : Neighbor) :
    histories (putNeighbor s n) = histories s := rfl

@[simp] theorem removeNeighbor_histories (s : State) (a : Ip6) :
    histories (removeNeighbor s a) = histories s := rfl

@[simp] theorem removeRouter_histories (s : State) (a : Ip6) :
    histories (removeRouter s a) = histories s := rfl

theorem fold_histories {α : Type} (f : State → α → State)
    (frame : ∀ s x, histories (f s x) = histories s) (s : State) (xs : List α) :
    histories (xs.foldl f s) = histories s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact (ih _).trans (frame _ _)

@[simp] theorem failArp_histories (s : State) (destination : Bytes) :
    histories (failArp s destination) = histories s := by
  unfold failArp
  exact fold_histories _ (fun acc q => emit_histories acc (.unresolved4 q)) _ _

@[simp] theorem failNeighbor_histories (s : State) (a : Ip6) :
    histories (failNeighbor s a) = histories s := by
  simp only [failNeighbor, removeNeighbor_histories]
  exact fold_histories _ (fun acc p => emit_histories acc (.addressUnreachable p 3)) _ _

@[simp] theorem reportAssigned_histories (s : State) (a : LocalAddress) :
    histories (reportAssigned s a) = histories s := by
  unfold reportAssigned
  split <;> simp [histories, emit]

@[simp] theorem installAddress_histories (s : State) (a : LocalAddress) (c : Choices)
    (multicastRa : Bool) : histories (installAddress s a c multicastRa) = histories s := by
  unfold installAddress
  dsimp only
  split_ifs <;> simp [histories, emit, reportAssigned]

@[simp] theorem removeAddress_histories (s : State) (a : Ip6) :
    histories (removeAddress s a) = histories s := by
  unfold removeAddress
  dsimp only
  split <;> simp [histories, emit]

@[simp] theorem learn_histories (s : State) (a : Ip6) (mac : Mac) (router : Option Bool) :
    histories (learn s a mac router) = histories s := by
  unfold learn
  dsimp only
  rw [fold_histories]
  · rfl
  · intro acc packet
    split <;> simp

theorem markNs_unique (s : State) (a : Ip6) (old : Unique s) : Unique (markNs s a) :=
  ⟨old.1, keys_replace _ _ _ old.2.1, old.2.2⟩

theorem markArp_unique (s : State) (a : Bytes) (old : Unique s) : Unique (markArp s a) :=
  ⟨keys_replace _ _ _ old.1, old.2.1, old.2.2⟩

theorem fold_unique {α : Type} (f : State → α → State)
    (safe : ∀ s x, Unique s → Unique (f s x)) (s : State) (xs : List α)
    (old : Unique s) : Unique (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact old
  | cons x xs ih => exact ih _ (safe _ _ old)

@[simp] theorem onLinkPrefix_histories (s : State) (p : PrefixInfo) :
    histories (onLinkPrefix s p) = histories s := by
  unfold onLinkPrefix
  split <;> rfl

@[simp] theorem autonomousPrefix_histories (s : State) (p : PrefixInfo)
    (authenticated multicastRa : Bool) (c : Choices) :
    histories (autonomousPrefix s p authenticated multicastRa c) = histories s := by
  unfold autonomousPrefix
  dsimp only
  split
  · rfl
  · split
    · split <;> simp
    · split_ifs <;> rfl

@[simp] theorem raOption_histories (s : State) (o : NdOption)
    (authenticated multicastRa : Bool) (c : Choices) :
    histories (raOption s o authenticated multicastRa c) = histories s := by
  cases o <;> simp only [raOption]
  all_goals try simp only [autonomousPrefix_histories, onLinkPrefix_histories]
  split <;> rfl

@[simp] theorem duplicateAddress_histories (s : State) (a : Ip6) :
    histories (duplicateAddress s a) = histories s := by
  unfold duplicateAddress
  dsimp only
  split
  all_goals
    change histories (removeAddress s a) = histories s
    exact removeAddress_histories _ _

@[simp] theorem dadSolicitation_histories (s : State) (a : LocalAddress) (source : Ip6) :
    histories (dadSolicitation s a source) = histories s := by
  unfold dadSolicitation
  dsimp only
  split_ifs <;> first | rfl | exact duplicateAddress_histories _ _

@[simp] theorem receiveNa_histories (s : State) (m : NdMessage)
    (router solicited override : Bool) (target : Ip6) (c : Choices) :
    histories (receiveNa s m router solicited override target c) = histories s := by
  unfold receiveNa
  split
  · rfl
  · dsimp only
    split
    · split
      · split <;> simp
      · rw [fold_histories]
        · split <;> simp
        · intro acc packet
          split <;> simp
    · split_ifs <;> simp

theorem ite_histories (b : Bool) (t e : State)
    (h : List (Bytes × Nat) × List (Ip6 × Nat) × List (Ip6 × Nat))
    (yes : histories t = h) (no : histories e = h) :
    histories (if b then t else e) = h := by
  cases b
  · exact no
  · exact yes

@[simp] theorem receiveRa_histories (s : State) (ip : IpFields) (m : NdMessage) (hop : Option Nat)
    (managed other : Bool) (lifetime : Nat) (reachable retrans : Option Nat)
    (authenticated : Bool) (c : Choices) :
    histories (receiveRa s ip m hop managed other lifetime reachable retrans authenticated c) = histories s := by
  unfold receiveRa
  dsimp only
  rw [raOptions_eq_fold]
  simp only [emit_histories]
  rw [fold_histories _ (fun acc o => raOption_histories acc o authenticated (Link.Nd.isMulticast ip.dst) c)]
  split
  · refine ite_histories _ _ _ _ ?_ ?_
    · simp only [learn_histories]
      simp only [histories, removeRouter]
      split_ifs <;> first | rfl | (split <;> rfl)
    · simp only [histories, removeRouter]
      split_ifs <;> first | rfl | (split <;> rfl)
  · split
    · simp only [putNeighbor_histories]
      simp only [histories, removeRouter]
      split_ifs <;> first | rfl | (split <;> rfl)
    · simp only [histories, removeRouter]
      split_ifs <;> first | rfl | (split <;> rfl)

@[simp] theorem receiveRedirect_histories (s : State) (ip : IpFields) (m : NdMessage)
    (target destination : Ip6) (c : Choices) :
    histories (receiveRedirect s ip m target destination c) = histories s := by
  unfold receiveRedirect
  split
  · rfl
  · dsimp only
    split
    · split
      · rfl
      · split <;> rfl
    · exact learn_histories _ _ _ _

@[simp] theorem receiveArp_histories (s : State) (p : ArpPacket) :
    histories (receiveArp s p) = histories s := by
  unfold receiveArp
  split
  · rfl
  split
  · rfl
  · dsimp only
    split
    all_goals
      try simp only [emit_histories]
      rw [fold_histories _ (fun acc packet => emit_histories acc (.ipv4 p.sha packet))]
      split_ifs <;> rfl

@[simp] theorem confirm_histories (s : State) (a : Ip6) :
    histories (confirm s a) = histories s := by
  unfold confirm
  split
  · split <;> simp
  · rfl

@[simp] theorem collectNeighbor_histories (s : State) (a : Ip6) :
    histories (collectNeighbor s a) = histories s := by
  unfold collectNeighbor
  split
  · split <;> rfl
  · rfl

@[simp] theorem expireAddress_histories (s : State) (a : Ip6) :
    histories (expireAddress s a) = histories s := by
  unfold expireAddress
  split
  · rfl
  · split
    · simp
    · split <;> rfl

theorem emit_unique (s : State) (o : Output) (old : Unique s) : Unique (emit s o) :=
  unique_frame (emit_histories _ _) old

theorem serviceNeighbor_unique (s : State) (a : Ip6) (old : Unique s) :
    Unique (serviceNeighbor s a) := by
  cases found : neighbor s a with
  | none => simpa only [serviceNeighbor, found] using old
  | some entry =>
    cases picked : solicitationSource s entry.source <;> cases link : entry.mac <;>
      simp only [serviceNeighbor, found]
    all_goals split_ifs
    all_goals try simp_all only
    all_goals first
    | exact old
    | exact unique_frame (failNeighbor_histories s a) old
    | exact ⟨old.1, keys_replace _ _ _ old.2.1, old.2.2⟩

theorem sendToHop_unique (s : State) (p : Packet6) (hop : Ip6) (old : Unique s) :
    Unique (sendToHop s p hop) := by
  unfold sendToHop
  repeat' first
  | exact emit_unique _ _ old
  | exact serviceNeighbor_unique _ _ (unique_frame (putNeighbor_histories _ _) old)
  | split

theorem routePacket_unique (s : State) (p : Packet6) (old : Unique s) :
    Unique (routePacket s p) := by
  unfold routePacket
  split
  · exact emit_unique _ _ old
  · apply sendToHop_unique
    split <;> exact old

theorem send6_unique (s : State) (p : Packet6) (old : Unique s) : Unique (send6 s p) := by
  unfold send6
  split
  · exact old
  · split
    · exact emit_unique _ _ old
    · split
      · exact routePacket_unique _ _ old
      · exact old

theorem receiveNs_unique (s : State) (ip : IpFields) (m : NdMessage) (target : Ip6)
    (c : Choices) (old : Unique s) : Unique (receiveNs s ip m target c) := by
  unfold receiveNs
  split
  · exact old
  · split
    · exact unique_frame (dadSolicitation_histories _ _ _) old
    · dsimp only
      generalize prepared : (if ip.src == unspecified then s else
        match sourceMac m c with
        | some mac => learn s ip.src mac none
        | none => s) = learned
      have safe : Unique learned := by
        rw [← prepared]
        split
        · exact old
        · split
          · exact unique_frame (learn_histories _ _ _ _) old
          · exact old
      split
      · exact safe
      · exact sendToHop_unique _ _ _ safe

theorem receiveNd_unique (s : State) (ip : IpFields) (m : NdMessage) (authenticated : Bool)
    (c : Choices) (old : Unique s) : Unique (receiveNd s ip m authenticated c) := by
  unfold receiveNd
  split
  · exact old
  · split
    · exact old
    · exact unique_frame (receiveRa_histories _ _ _ _ _ _ _ _ _ _ _) old
    · exact receiveNs_unique _ _ _ _ _ old
    · split
      · split
        · exact unique_frame (duplicateAddress_histories _ _) old
        · exact old
      · exact unique_frame (receiveNa_histories _ _ _ _ _ _ _) old
    · exact unique_frame (receiveRedirect_histories _ _ _ _ _ _) old

theorem serviceDad_unique (s : State) (a : Ip6) (old : Unique s) :
    Unique (serviceDad s a) := by
  unfold serviceDad
  split
  · exact old
  · dsimp only
    split
    · exact old
    · split
      · exact unique_frame (reportAssigned_histories _ _) old
      · split
        · exact old
        · split <;> simp only [Unique, emit, markNs] <;>
            exact ⟨old.1, keys_replace _ _ _ old.2.1, old.2.2⟩

theorem serviceRs_unique (s : State) (old : Unique s) : Unique (serviceRs s) := by
  unfold serviceRs
  split_ifs <;> exact old

theorem serviceAnnouncement_unique (s : State) (a : Ip6) (old : Unique s) :
    Unique (serviceAnnouncement s a) := by
  unfold serviceAnnouncement
  cases found : s.announcements.find? (fun row => row.target == a) with
  | none => simpa only [found] using old
  | some entry =>
    cases previous : s.lastNa.find? (fun row => row.1 == a) <;>
      simp_all only <;> split_ifs
    all_goals first
    | exact old
    | (simp only [Unique, emit]; exact ⟨old.1, old.2.1, keys_replace _ _ _ old.2.2⟩)

theorem validateArpEntry_unique (s : State) (a : Bytes) (old : Unique s) :
    Unique (validateArpEntry s a) := by
  cases aging : s.config.arpAging <;>
    cases found : s.arp.find? (fun row => row.spa == a) <;>
    cases source : s.config.ipv4.head? <;>
    simp only [validateArpEntry, aging, found, source]
  all_goals first
  | exact old
  | (split_ifs <;> first
      | exact old
      | exact ⟨keys_replace _ _ _ old.1, old.2.1, old.2.2⟩)

theorem serviceArp_unique (s : State) (p : Packet4) (old : Unique s) :
    Unique (serviceArp s p) := by
  unfold serviceArp
  split
  · exact old
  · exact emit_unique _ _ (markArp_unique _ _ old)

theorem send4_unique (s : State) (p : Packet4) (old : Unique s) :
    Unique (send4 s p) := by
  unfold send4
  split
  · exact old
  · split
    · exact emit_unique _ _ old
    · exact serviceArp_unique _ _ old

theorem expireHistory_unique (s : State) (old : Unique s) : Unique (expireHistory s) :=
  ⟨keys_filter _ _ old.1, keys_filter _ _ old.2.1, keys_filter _ _ old.2.2⟩

theorem expireCaches_unique (s : State) (old : Unique s) : Unique (expireCaches s) := by
  unfold expireCaches
  dsimp only
  apply fold_unique (fun acc r => removeRouter acc r.address)
    (fun acc (r : Router) h => unique_frame (removeRouter_histories acc r.address) h)
  exact fold_unique (fun acc e => validateArpEntry acc e.spa)
    (fun acc (e : ArpEntry) => validateArpEntry_unique acc e.spa) _ _ old

theorem tick_unique (s : State) (c : Choices) (old : Unique s) : Unique (tick s c) := by
  unfold tick
  generalize agedEq : expireCaches (expireHistory { s with now := s.now + 1 }) = aged
  try dsimp only
  have start : Unique aged := by
    rw [← agedEq]
    exact expireCaches_unique _ (expireHistory_unique { s with now := s.now + 1 } old)
  generalize arpEq : aged.arpPending.foldl serviceArp aged = afterArp
  have arp : Unique afterArp := by
    rw [← arpEq]
    exact fold_unique serviceArp serviceArp_unique aged aged.arpPending start
  split
  · exact arp
  · generalize randomEq : (if afterArp.randomizeAt ≤ afterArp.now then
        { afterArp with
          reachableTime := reachableSample c afterArp.baseReachableTime
          randomizeAt := afterArp.now + 7200000 } else afterArp) = randomState
    have randomized : Unique randomState := by
      rw [← randomEq]
      split <;> exact arp
    generalize expireEq : randomState.addresses.foldl
      (fun acc a => expireAddress acc a.address) randomState = expiredState
    have expired : Unique expiredState := by
      rw [← expireEq]
      exact fold_unique _
        (fun acc (a : LocalAddress) h => unique_frame (expireAddress_histories acc a.address) h)
        randomState randomState.addresses randomized
    generalize dadEq : expiredState.addresses.foldl
      (fun acc a => serviceDad acc a.address) expiredState = dadState
    have dad : Unique dadState := by
      rw [← dadEq]
      exact fold_unique _ (fun acc (a : LocalAddress) => serviceDad_unique acc a.address)
        expiredState expiredState.addresses expired
    generalize neighborEq : dadState.neighbors.foldl
      (fun acc n => serviceNeighbor acc n.address) dadState = neighborState
    have neighbors : Unique neighborState := by
      rw [← neighborEq]
      exact fold_unique _ (fun acc (n : Neighbor) => serviceNeighbor_unique acc n.address)
        dadState dadState.neighbors dad
    generalize rsEq : serviceRs neighborState = rsState
    have rs : Unique rsState := by
      rw [← rsEq]
      exact serviceRs_unique neighborState neighbors
    generalize clearedEq :
      ({ rsState with delayed := rsState.delayed.filter (fun d => d.due > rsState.now) } : State) = delayedState
    have cleared : Unique delayedState := by
      rw [← clearedEq]
      exact rs
    generalize flushedEq : (rsState.delayed.filter fun d => d.due ≤ rsState.now).foldl
      (fun acc d => if assigned acc d.packet.source then
        sendToHop acc d.packet d.packet.destination else acc) delayedState = flushed
    have flushedUnique : Unique flushed := by
      rw [← flushedEq]
      apply fold_unique _ (fun acc (d : Delayed) h => ?_) _ _ cleared
      split
      · exact sendToHop_unique _ _ _ h
      · exact h
    exact fold_unique _ (fun acc (a : Announcement) => serviceAnnouncement_unique acc a.target)
      flushed flushed.announcements flushedUnique

theorem reinitialize_histories (s : State) (c : Choices) :
    histories (reinitialize s c) = histories s := by
  let failedState := s.neighbors.foldl (fun acc n => failNeighbor acc n.address) s
  have failed : histories failedState = histories s :=
    fold_histories _ (fun acc (n : Neighbor) => failNeighbor_histories acc n.address) _ _
  let invalidatedState := failedState.addresses.foldl (fun acc a => emit acc (.invalidated a.address)) failedState
  have invalidated : histories invalidatedState = histories failedState :=
    fold_histories _ (fun acc (a : LocalAddress) => emit_histories acc (.invalidated a.address)) _ _
  unfold reinitialize
  rw [installAddress_histories]
  rw [fold_histories _ (fun acc a => installAddress_histories acc a c false)]
  simp only [emit_histories]
  change histories invalidatedState = histories s
  exact invalidated.trans failed

theorem reinitialize_unique (s : State) (c : Choices) (old : Unique s) :
    Unique (reinitialize s c) :=
  unique_frame (reinitialize_histories s c) old

theorem linkAddressChanged_unique (s : State) (mac : Mac) (c : Choices) (old : Unique s) :
    Unique (linkAddressChanged s mac c) := by
  unfold linkAddressChanged
  split <;> exact old

theorem rawEffects_unique (s : State) (a : Action) (c : Choices) (old : Unique s) :
    Unique (rawEffects s a c).2 := by
  cases a <;> simp only [rawEffects]
  · exact tick_unique _ _ old
  · exact send4_unique _ _ old
  · exact unique_frame (receiveArp_histories _ _) old
  · exact send6_unique _ _ old
  · exact receiveNd_unique _ _ _ _ _ old
  · split
    · exact unique_frame (installAddress_histories _ _ _ _) old
    · exact old
  · split
    · exact emit_unique _ _ (unique_frame (removeAddress_histories _ _) old)
    · exact old
  · split
    · exact unique_frame (confirm_histories _ _) old
    · exact old
  · exact unique_frame (failNeighbor_histories _ _) old
  · exact unique_frame (collectNeighbor_histories _ _) old
  · exact old
  · exact unique_frame (failArp_histories _ _) old
  · exact reinitialize_unique _ _ old
  · exact linkAddressChanged_unique _ _ _ old
  · split <;> exact old

theorem collectFor_unique (fuel : Nat) (s : State) (a : Action) (c : Choices)
    (old : Unique s) : Unique (collectFor fuel s a c) := by
  obtain ⟨_, _, arp, ns, na⟩ := LinkCollection.collectFor_frame fuel s a c
  exact unique_frame (by simp only [histories, arp, ns, na]) old

theorem effects_unique (s : State) (a : Action) (c : Choices) (old : Unique s) :
    Unique (effects s a c).2 := by
  cases a <;> simp only [effects]
  all_goals first
  | exact rawEffects_unique _ _ _ (collectFor_unique _ _ _ _ old)
  | exact rawEffects_unique _ _ _ old

theorem step_unique (s : State) (a : Action) (c : Choices) (old : Unique s) :
    Unique (step s a c).2 := by
  have safe := effects_unique s a c old
  cases a <;> simp only [step]
  all_goals first
  | exact safe
  | (split <;> assumption)

theorem initial_unique (config : Config) (c : Choices) : Unique (initial config c) := by
  unfold initial
  apply unique_frame (installAddress_histories _ _ _ _)
  exact ⟨by simp, by simp, by simp⟩

theorem run_unique {s t : State} {actions : List Action} {outputs : List (Option Output)}
    (run : Run s actions outputs t) (old : Unique s) : Unique t := by
  induction run with
  | nil => exact old
  | @cons s0 s1 s2 a acts o os head _ ih =>
    obtain ⟨c, h⟩ := head
    apply ih
    have safe := step_unique s0 a c old
    rw [h] at safe
    exact safe

theorem reachable_unique {s t : State} {actions : List Action} {outputs : List (Option Output)}
    (initial : Initial s) (run : Run s actions outputs t) : Unique t := by
  obtain ⟨config, c, _, rfl⟩ := initial
  exact run_unique run (initial_unique config c)

#print axioms reachable_unique

theorem history_lengths (s : State) (unique : Unique s) :
    s.lastArp.length ≤ (arpReservations s).length ∧
    s.lastNs.length ≤ (nsReservations s).length ∧
    s.lastNa.length ≤ (naReservations s).length := by
  constructor
  · have included : s.lastArp.map Prod.fst ⊆ arpReservations s := by
      intro key member
      simp [arpReservations, member]
    simpa using unique.1.length_le_of_subset included
  · constructor
    · have included : s.lastNs.map Prod.fst ⊆ nsReservations s := by
        intro key member
        simp [nsReservations, member]
      simpa using unique.2.1.length_le_of_subset included
    · have included : s.lastNa.map Prod.fst ⊆ naReservations s := by
        intro key member
        simp [naReservations, member]
      simpa using unique.2.2.length_le_of_subset included

/-- Count stored runtime rows, including cooldown histories. Payload bytes
remain owned by the world and trusted configuration is excluded. -/
def rows (s : State) : Nat :=
  s.arp.length + s.arpPending.length + s.addresses.length + s.neighbors.length +
    s.delayed.length + s.announcements.length + s.destinations.length +
    s.prefixes.length + s.routers.length + s.routerTried.length +
    s.lastArp.length + s.lastNs.length + s.lastNa.length

theorem rows_reserved (s : State) (unique : Unique s) : rows s ≤ workReserve s := by
  obtain ⟨arp, ns, na⟩ := history_lengths s unique
  have neighbors := Nat.le_mul_of_pos_right (s.neighbors.length + s.delayed.length)
    (Nat.zero_lt_succ s.config.queueCapacity)
  simp only [Nat.succ_eq_add_one] at neighbors
  simp only [rows, workReserve]
  omega

theorem reachable_rows {s t : State} {actions : List Action} {outputs : List (Option Output)}
    (initial : Initial s) (run : Run s actions outputs t) : rows t ≤ t.config.workCapacity := by
  have reserved := rows_reserved t (reachable_unique initial run)
  obtain ⟨config, c, valid, rfl⟩ := initial
  have budget := LinkCapacity.run_work_bound run (LinkCapacity.initial_bounds config c valid).1
  exact reserved.trans budget

#print axioms reachable_rows

end LinkHistoryCapacity
