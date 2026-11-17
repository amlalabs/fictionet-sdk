import TimerCapacity
import LinkCollection

/-! Runtime actions preserve the queue and configuration invariants used
by the timer progress proof. -/

namespace LinkQueueCapacity

open LinkEngineSpec LinkWorkCapacity LinkTimerCapacity

def Queues (s : State) : Prop :=
  ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity

structure Safe (t s : State) : Prop where
  queueCapacity : t.config.queueCapacity = s.config.queueCapacity
  workCapacity : t.config.workCapacity = s.config.workCapacity
  outputCapacity : t.config.outputCapacity = s.config.outputCapacity
  queues : 0 < s.config.queueCapacity → Queues s → Queues t

theorem Safe.refl (s : State) : Safe s s := by
  constructor <;> first | rfl | exact fun _ old => old

theorem Safe.trans {u t s : State} (left : Safe u t) (right : Safe t s) : Safe u s := by
  constructor
  · exact left.queueCapacity.trans right.queueCapacity
  · exact left.workCapacity.trans right.workCapacity
  · exact left.outputCapacity.trans right.outputCapacity
  · intro positive old
    exact left.queues (by simpa only [right.queueCapacity] using positive) (right.queues positive old)

theorem Safe.of_frame {t s : State} (config : t.config = s.config)
    (neighbors : t.neighbors = s.neighbors) : Safe t s := by
  constructor
  · rw [config]
  · rw [config]
  · rw [config]
  · intro _ old
    simpa only [Queues, config, neighbors] using old

theorem emit_safe (s : State) (o : Output) : Safe (emit s o) s :=
  Safe.of_frame rfl rfl

theorem putNeighbor_safe (s : State) (n : Neighbor)
    (fits : Queues s → n.queue.length ≤ s.config.queueCapacity) : Safe (putNeighbor s n) s := by
  constructor
  · rfl
  · rfl
  · rfl
  · intro _ old
    exact queues_putNeighbor s n s.config.queueCapacity old (fits old)

theorem fold_safe {α : Type} (f : State → α → State)
    (safe : ∀ s x, Safe (f s x) s) (s : State) (xs : List α) : Safe (xs.foldl f s) s := by
  induction xs generalizing s with
  | nil => exact Safe.refl _
  | cons x xs ih => exact (ih _).trans (safe _ _)

theorem removeNeighbor_safe (s : State) (a : Ip6) : Safe (removeNeighbor s a) s := by
  constructor
  · rfl
  · rfl
  · rfl
  · intro _ old
    exact queues_removeNeighbor s a s.config.queueCapacity old

theorem removeAddress_safe (s : State) (a : Ip6) : Safe (removeAddress s a) s := by
  have config := (removeAddress_below s a).config
  constructor
  · rw [config]
  · rw [config]
  · rw [config]
  · intro _ old
    unfold Queues
    rw [config]
    exact queues_removeAddress s a s.config.queueCapacity old

theorem failNeighbor_safe (s : State) (a : Ip6) : Safe (failNeighbor s a) s := by
  have config := (failNeighbor_below s a).config
  constructor
  · rw [config]
  · rw [config]
  · rw [config]
  · intro _ old
    unfold Queues
    rw [config]
    exact queues_failNeighbor s a s.config.queueCapacity old

theorem sendToHop_safe (s : State) (p : Packet6) (hop : Ip6) : Safe (sendToHop s p hop) s := by
  have config := sendToHop_config s p hop
  constructor
  · rw [config]
  · rw [config]
  · rw [config]
  · intro positive old
    unfold Queues
    rw [config]
    exact queues_sendToHop s p hop old positive

theorem installAddress_frame (s : State) (a : LocalAddress) (c : Choices) (multicastRa : Bool) :
    (installAddress s a c multicastRa).config = s.config ∧
      (installAddress s a c multicastRa).neighbors = s.neighbors := by
  unfold installAddress
  dsimp only
  split_ifs <;> simp [emit, reportAssigned]

theorem installAddress_safe (s : State) (a : LocalAddress) (c : Choices) (multicastRa : Bool) :
    Safe (installAddress s a c multicastRa) s :=
  Safe.of_frame (installAddress_frame s a c multicastRa).1 (installAddress_frame s a c multicastRa).2

theorem learn_safe (s : State) (a : Ip6) (mac : Mac) (router : Option Bool) : Safe (learn s a mac router) s := by
  have sendSafe : ∀ (acc : State) (p : Packet6),
      Safe (if assigned acc p.source then emit acc (.ipv6 mac p) else acc) acc := by
    intro acc p
    split
    · exact emit_safe _ _
    · exact Safe.refl _
  unfold learn
  dsimp only
  apply (fold_safe _ sendSafe _ _).trans (putNeighbor_safe s _ ?_)
  intro _
  exact Nat.zero_le _

theorem routePacket_safe (s : State) (p : Packet6) : Safe (routePacket s p) s := by
  unfold routePacket
  split
  · exact emit_safe _ _
  · apply (sendToHop_safe _ _ _).trans ?_
    split
    all_goals exact Safe.of_frame rfl rfl

theorem send6_safe (s : State) (p : Packet6) : Safe (send6 s p) s := by
  unfold send6
  split
  · exact Safe.refl _
  · split
    · exact emit_safe _ _
    · split
      · exact routePacket_safe _ _
      · exact Safe.refl _

theorem onLinkPrefix_frame (s : State) (p : PrefixInfo) :
    (onLinkPrefix s p).config = s.config ∧ (onLinkPrefix s p).neighbors = s.neighbors := by
  unfold onLinkPrefix
  split <;> exact ⟨rfl, rfl⟩

theorem autonomousPrefix_safe (s : State) (p : PrefixInfo) (authenticated multicastRa : Bool) (c : Choices) :
    Safe (autonomousPrefix s p authenticated multicastRa c) s := by
  unfold autonomousPrefix
  dsimp only
  split
  · exact Safe.refl _
  · split
    · split
      · exact Safe.refl _
      · exact installAddress_safe _ _ _ _
    · split_ifs <;> exact Safe.of_frame rfl rfl

theorem raOption_safe (s : State) (o : NdOption) (authenticated multicastRa : Bool) (c : Choices) :
    Safe (raOption s o authenticated multicastRa c) s := by
  cases o <;> simp only [raOption]
  all_goals first
  | exact Safe.refl _
  | (split <;> exact Safe.of_frame rfl rfl)
  | exact (autonomousPrefix_safe _ _ _ _ _).trans
      (Safe.of_frame (onLinkPrefix_frame _ _).1 (onLinkPrefix_frame _ _).2)

theorem duplicateAddress_safe (s : State) (a : Ip6) : Safe (duplicateAddress s a) s := by
  let gone := emit (removeAddress s a) (.duplicate a)
  have goneSafe : Safe gone s := (emit_safe _ _).trans (removeAddress_safe s a)
  unfold duplicateAddress
  dsimp only
  split
  · apply (emit_safe _ .ipv6Disabled).trans (Safe.trans ?_ goneSafe)
    constructor
    · rfl
    · rfl
    · rfl
    · intro _ _ n member
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      exact Nat.zero_le _
  · exact (emit_safe _ _).trans (removeAddress_safe _ _)

theorem dadSolicitation_safe (s : State) (a : LocalAddress) (source : Ip6) :
    Safe (dadSolicitation s a source) s := by
  unfold dadSolicitation
  dsimp only
  split_ifs
  all_goals first | exact duplicateAddress_safe _ _ | exact Safe.of_frame rfl rfl

theorem confirm_safe (s : State) (a : Ip6) : Safe (confirm s a) s := by
  unfold confirm
  split
  · rename_i n found
    split
    · exact Safe.refl _
    · apply putNeighbor_safe
      intro old
      exact old n (List.mem_of_find?_eq_some found)
  · exact Safe.refl _

theorem collectNeighbor_safe (s : State) (a : Ip6) : Safe (collectNeighbor s a) s := by
  unfold collectNeighbor
  split
  · split
    · constructor
      · rfl
      · rfl
      · rfl
      · intro _ old n member
        exact old n (List.mem_filter.mp member).1
    · exact Safe.refl _
  · exact Safe.refl _

theorem collectDestination_safe (s : State) (a : Ip6) : Safe (collectDestination s a) s :=
  Safe.of_frame rfl rfl

theorem serviceArp_safe (s : State) (p : Packet4) : Safe (serviceArp s p) s := by
  unfold serviceArp
  split
  · exact Safe.refl _
  · exact Safe.of_frame rfl rfl

theorem send4_safe (s : State) (p : Packet4) : Safe (send4 s p) s := by
  unfold send4
  split
  · exact Safe.refl _
  · split
    · exact emit_safe _ _
    · exact (serviceArp_safe _ _).trans (Safe.of_frame rfl rfl)

theorem receiveArp_safe (s : State) (p : ArpPacket) : Safe (receiveArp s p) s := by
  unfold receiveArp
  split
  · exact Safe.refl _
  split
  · exact Safe.refl _
  · dsimp only
    split
    all_goals
      try apply (emit_safe _ _).trans
      apply (fold_safe _ (fun acc (packet : Packet4) => emit_safe acc (.ipv4 p.sha packet)) _ _).trans ?_
      split_ifs <;> exact Safe.of_frame rfl rfl

theorem linkAddressChanged_safe (s : State) (mac : Mac) (c : Choices) :
    Safe (linkAddressChanged s mac c) s := by
  unfold linkAddressChanged
  split
  · exact Safe.refl _
  · constructor
    · rfl
    · rfl
    · rfl
    · exact fun _ old => old

theorem receiveRedirect_safe (s : State) (ip : IpFields) (m : NdMessage)
    (target destination : Ip6) (c : Choices) : Safe (receiveRedirect s ip m target destination c) s := by
  unfold receiveRedirect
  split
  · exact Safe.refl _
  · dsimp only
    split
    · split
      · exact Safe.of_frame rfl rfl
      · split
        · rename_i n found
          refine (putNeighbor_safe _ _ ?_).trans ?_
          · intro old
            exact old n (List.mem_of_find?_eq_some found)
          · exact Safe.of_frame rfl rfl
        · exact Safe.of_frame rfl rfl
    · exact (learn_safe _ _ _ _).trans (Safe.of_frame rfl rfl)

theorem receiveNs_safe (s : State) (ip : IpFields) (m : NdMessage) (target : Ip6) (c : Choices) :
    Safe (receiveNs s ip m target c) s := by
  unfold receiveNs
  split
  · exact Safe.refl _
  · rename_i a found
    split
    · exact dadSolicitation_safe _ _ _
    · dsimp only
      generalize prepared : (if ip.src == unspecified then s else
        match sourceMac m c with
        | some mac => learn s ip.src mac none
        | none => s) = learned
      have learnedSafe : Safe learned s := by
        rw [← prepared]
        split
        · exact Safe.refl _
        · split
          · exact learn_safe _ _ _ _
          · exact Safe.refl _
      split
      · refine Safe.trans (t := learned) ?_ learnedSafe
        exact Safe.of_frame rfl rfl
      · exact (sendToHop_safe _ _ _).trans learnedSafe

theorem receiveNa_safe (s : State) (m : NdMessage) (router solicited override : Bool)
    (target : Ip6) (c : Choices) : Safe (receiveNa s m router solicited override target c) s := by
  have sendSafe : ∀ (acc : State) (p : Packet6) (mac : Mac),
      Safe (if assigned acc p.source then emit acc (.ipv6 mac p) else acc) acc := by
    intro acc p mac
    split
    · exact emit_safe _ _
    · exact Safe.refl _
  unfold receiveNa
  split
  · exact Safe.refl _
  · rename_i n found
    have member : n ∈ s.neighbors := List.mem_of_find?_eq_some found
    dsimp only
    generalize prepared : (if n.isRouter && !router then removeRouter s target else s) = base
    have baseSafe : Safe base s := by
      rw [← prepared]
      split <;> exact Safe.of_frame rfl rfl
    have baseNeighbors : base.neighbors = s.neighbors := by
      rw [← prepared]
      split <;> rfl
    have baseMember : n ∈ base.neighbors := by rw [baseNeighbors]; exact member
    split
    · split
      · exact baseSafe
      · rename_i mac supplied
        apply (fold_safe _ (fun acc p => sendSafe acc p mac) _ _).trans
          ((putNeighbor_safe base _ ?_).trans baseSafe)
        intro _
        exact Nat.zero_le _
    · split_ifs
      all_goals first
      | exact baseSafe
      | (apply (putNeighbor_safe base _ ?_).trans baseSafe
         intro old
         exact old n baseMember)

theorem receiveRa_safe (s : State) (ip : IpFields) (m : NdMessage) (hop : Option Nat)
    (managed other : Bool) (lifetime : Nat) (reachable retrans : Option Nat)
    (authenticated : Bool) (c : Choices) :
    Safe (receiveRa s ip m hop managed other lifetime reachable retrans authenticated c) s := by
  let existing := s.routers.any (fun r => r.address == ip.src)
  let capacity := s.config.routerCapacity
  let victim := (c.sample 9 s.routers.length).val
  let first := if lifetime > 0 && !existing && s.routers.length ≥ capacity && victim > 0 then
    match s.routers[victim - 1]? with
    | some r => removeRouter s r.address
    | none => s
    else s
  have firstSafe : Safe first s := by
    dsimp only [first]
    split
    · split <;> exact Safe.of_frame rfl rfl
    · exact Safe.refl _
  let admit := existing || first.routers.length < capacity
  let second := if lifetime = 0 then removeRouter first ip.src else if existing then
    { first with routers := first.routers.map (fun r => if r.address == ip.src then
      { r with expires := first.now + 1000 * lifetime } else r) }
    else if admit then
    { first with routers := first.routers ++ [{ address := ip.src, expires := first.now + 1000 * lifetime }] }
    else first
  have secondSafe : Safe second first := by
    dsimp only [second]
    split_ifs <;> exact Safe.of_frame rfl rfl
  let base := match reachable with
    | some n => if n = 0 then second.baseReachableTime else n
    | none => second.baseReachableTime
  let changed := base != second.baseReachableTime
  let parameters := { second with
    curHopLimit := match hop with
      | some n => if n = 0 then second.curHopLimit else n
      | none => second.curHopLimit,
    baseReachableTime := base,
    reachableTime := if changed then reachableSample c base else second.reachableTime,
    randomizeAt := if changed then second.now + 7200000 else second.randomizeAt,
    retransTimer := match retrans with
      | some n => if n = 0 then second.retransTimer else n
      | none => second.retransTimer,
    sawRa := true,
    rsStopped := second.rsStopped || (second.rsSent > 0 && lifetime > 0) }
  have parametersSafe : Safe parameters second := Safe.of_frame rfl rfl
  let learned := match sourceMac m c with
    | some mac =>
      if (neighbor parameters ip.src).isSome ||
          parameters.routers.any (fun r => r.address == ip.src)
      then learn parameters ip.src mac (some true) else parameters
    | none => match neighbor parameters ip.src with
      | some n => putNeighbor parameters { n with isRouter := true }
      | none => parameters
  have learnedSafe : Safe learned parameters := by
    dsimp only [learned]
    split
    · split
      · exact learn_safe _ _ _ _
      · exact Safe.refl _
    · split
      · rename_i n found
        apply putNeighbor_safe
        intro old
        exact old n (List.mem_of_find?_eq_some found)
      · exact Safe.refl _
  let options := m.options.foldl (fun acc o => raOption acc o authenticated (Link.Nd.isMulticast ip.dst) c) learned
  have optionsSafe : Safe options learned := fold_safe _
    (fun acc o => raOption_safe acc o authenticated (Link.Nd.isMulticast ip.dst) c) learned m.options
  simp only [receiveRa, raOptions_eq_fold]
  change Safe (emit (emit options (.configurationFlags managed other))
    (.parameters options.curHopLimit options.linkMtu options.reachableTime options.retransTimer)) s
  exact (emit_safe _ _).trans ((emit_safe _ _).trans
    (optionsSafe.trans (learnedSafe.trans (parametersSafe.trans (secondSafe.trans firstSafe)))))

theorem receiveNd_safe (s : State) (ip : IpFields) (m : NdMessage) (authenticated : Bool) (c : Choices) :
    Safe (receiveNd s ip m authenticated c) s := by
  unfold receiveNd
  split
  · exact Safe.refl _
  · split
    · exact Safe.refl _
    · exact receiveRa_safe _ _ _ _ _ _ _ _ _ _ _
    · exact receiveNs_safe _ _ _ _ _
    · split
      · split
        · exact duplicateAddress_safe _ _
        · exact Safe.refl _
      · exact receiveNa_safe _ _ _ _ _ _ _
    · exact receiveRedirect_safe _ _ _ _ _ _

theorem reinitialize_safe (s : State) (c : Choices) : Safe (reinitialize s c) s := by
  let retained := s.addresses.filter (fun a => alive s.now a.validUntil)
  let failed := s.neighbors.foldl (fun acc n => failNeighbor acc n.address) s
  have failedSafe : Safe failed s :=
    fold_safe _ (fun acc (n : Neighbor) => failNeighbor_safe acc n.address) s s.neighbors
  let invalidated := failed.addresses.foldl (fun acc a => emit acc (.invalidated a.address)) failed
  have invalidatedSafe : Safe invalidated failed :=
    fold_safe _ (fun acc (a : LocalAddress) => emit_safe acc (.invalidated a.address)) failed failed.addresses
  let cleared := { invalidated with
    ipv6Enabled := true, rsSent := 0, rsStopped := false, sawRa := false,
    reportedNoRouters := false, rsDue := invalidated.now + (c.sample 1 1000).val,
    addresses := [], neighbors := [], destinations := [], prefixes := [], routers := [],
    out := invalidated.out.filter (fun o => !o.isNd),
    routerCursor := 0, routerTried := [], arp := [], arpPending := [], delayed := [], announcements := [] }
  have clearedSafe : Safe cleared invalidated := by
    constructor
    · rfl
    · rfl
    · rfl
    · intro _ _
      simp [Queues, cleared]
  let joined := emit (emit cleared (.listen Link.Nd.allNodes)) (.join Link.Nd.allNodes)
  have joinedSafe : Safe joined cleared := (emit_safe _ _).trans (emit_safe _ _)
  let restored := retained.foldl (fun acc a => installAddress acc a c false) joined
  have restoredSafe : Safe restored joined :=
    fold_safe _ (fun acc a => installAddress_safe acc a c false) joined retained
  change Safe (installAddress restored
    { address := linkLocalAddress restored, autoconfigured := true,
      hardwareDerived := restored.config.hardwareDerivedId, prefixLength := 64 } c false) s
  exact (installAddress_safe _ _ _ _).trans (restoredSafe.trans
    (joinedSafe.trans (clearedSafe.trans (invalidatedSafe.trans failedSafe))))

theorem tick_safe (s : State) (c : Choices) : Safe (tick s c) s := by
  have config := (tick_storage s c).1
  constructor
  · rw [config]
  · rw [config]
  · rw [config]
  · intro positive old
    unfold Queues
    rw [config]
    exact tick_queues s c old positive

theorem rawEffects_safe (s : State) (a : Action) (c : Choices) : Safe (rawEffects s a c).2 s := by
  cases a <;> simp only [rawEffects]
  case tick => exact tick_safe _ _
  case send4 => exact send4_safe _ _
  case arp => exact receiveArp_safe _ _
  case send6 => exact send6_safe _ _
  case nd => exact receiveNd_safe _ _ _ _ _
  case install =>
    split
    · exact installAddress_safe _ _ _ _
    · exact Safe.refl _
  case withdraw =>
    split
    · exact (emit_safe _ _).trans (removeAddress_safe _ _)
    · exact Safe.refl _
  case progress =>
    split
    · exact confirm_safe _ _
    · exact Safe.refl _
  case linkFailure => exact failNeighbor_safe _ _
  case collectNeighbor => exact collectNeighbor_safe _ _
  case collectDestination => exact collectDestination_safe _ _
  case arpFailure =>
    unfold failArp
    exact (fold_safe _ (fun acc (q : Packet4) => emit_safe acc (.unresolved4 q)) _ _).trans
      (Safe.of_frame rfl rfl)
  case reinitialize => exact reinitialize_safe _ _
  case linkAddressChanged => exact linkAddressChanged_safe _ _ _
  case drain => split <;> exact Safe.of_frame rfl rfl

theorem collectOne_safe (s : State) : Safe (collectOne s) s := by
  have config := (LinkCollection.collectOne_frame s).1
  constructor
  · rw [config]
  · rw [config]
  · rw [config]
  · intro _ old n member
    rw [config]
    exact old n (LinkCollection.collectOne_neighbors s member)

theorem collectFor_safe (fuel : Nat) (s : State) (a : Action) (c : Choices) :
    Safe (collectFor fuel s a c) s := by
  induction fuel generalizing s with
  | zero => exact Safe.refl _
  | succ fuel ih =>
    simp only [collectFor]
    split
    · exact Safe.refl _
    · exact (ih _).trans (collectOne_safe s)

theorem effects_safe (s : State) (a : Action) (c : Choices) : Safe (effects s a c).2 s := by
  cases a <;> simp only [effects]
  all_goals first
  | exact (rawEffects_safe _ _ _).trans (collectFor_safe _ _ _ _)
  | exact rawEffects_safe _ _ _

theorem step_safe (s : State) (a : Action) (c : Choices) : Safe (step s a c).2 s := by
  have raw := effects_safe s a c
  cases a <;> simp only [step]
  all_goals first
  | (split_ifs <;> first | exact raw | exact Safe.refl _)
  | exact raw

theorem run_safe {s t : State} {actions : List Action} {outputs : List (Option Output)}
    (run : Run s actions outputs t) : Safe t s := by
  induction run with
  | nil => exact Safe.refl _
  | @cons s0 s1 s2 a actions o outputs head tail ih =>
    obtain ⟨c, transition⟩ := head
    have safe := step_safe s0 a c
    rw [transition] at safe
    exact ih.trans safe

theorem initial_neighbors (config : Config) (c : Choices) : (initial config c).neighbors = [] := by
  unfold initial
  exact (installAddress_frame _ _ _ _).2

theorem initial_queues (config : Config) (c : Choices) : Queues (initial config c) := by
  simp [Queues, initial_neighbors]

#print axioms run_safe

end LinkQueueCapacity
