import Capacity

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

@[simp] theorem failNeighbor_histories (s : State) (a : Ip6) :
    histories (failNeighbor s a) = histories s := by
  simp only [failNeighbor, removeNeighbor_histories]
  exact fold_histories _ (fun acc p => emit_histories acc (.addressUnreachable p 3)) _ _

@[simp] theorem reportAssigned_histories (s : State) (a : LocalAddress) :
    histories (reportAssigned s a) = histories s := by
  unfold reportAssigned
  split <;> simp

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
  all_goals first | rfl | (solve | simp) | (split <;> rfl)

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

@[simp] theorem receiveRa_histories (s : State) (ip : IpFields) (m : NdMessage) (hop : Option Nat)
    (managed other : Bool) (lifetime : Nat) (reachable retrans : Option Nat)
    (authenticated : Bool) (c : Choices) :
    histories (receiveRa s ip m hop managed other lifetime reachable retrans authenticated c) = histories s := by
  unfold receiveRa
  dsimp only
  simp only [emit_histories]
  rw [fold_histories _ (fun acc o => raOption_histories acc o authenticated (Link.Nd.isMulticast ip.dst) c)]
  split
  · simp only [learn_histories]
    simp only [histories, removeRouter]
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
  · split <;> simp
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
  unfold serviceNeighbor
  repeat' first
  | exact old
  | exact unique_frame (putNeighbor_histories _ _) old
  | exact unique_frame (failNeighbor_histories _ _) old
  | exact unique_frame (putNeighbor_histories _ _) (emit_unique _ _ (markNs_unique _ _ old))
  | (split <;> dsimp only)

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

end LinkHistoryCapacity
