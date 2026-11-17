import TimerCapacity
import QueueCapacity

namespace LinkReceiveCapacity

open LinkEngineSpec LinkTimerCapacity LinkQueueCapacity

theorem fold_packets_out (s : State) (xs : List Packet6) (mac : Mac) :
    (xs.foldl (fun acc p => if assigned acc p.source then emit acc (.ipv6 mac p) else acc) s).out.length ≤
      s.out.length + xs.length := by
  have bound := fold_out
    (fun acc p => if assigned acc p.source then emit acc (.ipv6 mac p) else acc)
    xs s 1 (by
      intro t p
      split
      · simp only [emit_out]
        omega
      · omega)
  simpa only [Nat.mul_one] using bound

theorem learn_out (s : State) (address : Ip6) (mac : Mac) (router : Option Bool)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity) :
    (learn s address mac router).out.length ≤ s.out.length + s.config.queueCapacity := by
  let prior := neighbor s address
  let n := prior.getD { address, source := unspecified, due := s.now }
  let changed := n.mac != some mac
  let updated : Neighbor := { n with
    mac := some mac,
    isRouter := router.getD n.isRouter,
    nud := if prior.isNone || changed then .stale else n.nud,
    queue := [] }
  have outputs := fold_packets_out (putNeighbor s updated) (prior.map (·.queue) |>.getD []) mac
  change ((prior.map (·.queue) |>.getD []).foldl
    (fun acc p => if assigned acc p.source then emit acc (.ipv6 mac p) else acc)
    (putNeighbor s updated)).out.length ≤ _
  rw [putNeighbor_out] at outputs
  cases found : neighbor s address with
  | none =>
    have empty : ((prior.map (·.queue) |>.getD []) : List Packet6).length = 0 := by
      simp [prior, found]
    rw [empty] at outputs
    omega
  | some original =>
    have member : original ∈ s.neighbors := List.mem_of_find?_eq_some found
    have bounded := queues original member
    have queue : ((prior.map (·.queue) |>.getD []) : List Packet6).length =
        original.queue.length := by simp [prior, found]
    rw [queue] at outputs
    omega

theorem learn_out_weighted (s : State) (address : Ip6) (mac : Mac) (router : Option Bool)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity) :
    (learn s address mac router).out.length ≤
      s.out.length + s.neighbors.length * s.config.queueCapacity := by
  let prior := neighbor s address
  let n := prior.getD { address, source := unspecified, due := s.now }
  let changed := n.mac != some mac
  let updated : Neighbor := { n with
    mac := some mac,
    isRouter := router.getD n.isRouter,
    nud := if prior.isNone || changed then .stale else n.nud,
    queue := [] }
  have outputs := fold_packets_out (putNeighbor s updated) (prior.map (·.queue) |>.getD []) mac
  change ((prior.map (·.queue) |>.getD []).foldl
    (fun acc p => if assigned acc p.source then emit acc (.ipv6 mac p) else acc)
    (putNeighbor s updated)).out.length ≤ _
  rw [putNeighbor_out] at outputs
  cases found : neighbor s address with
  | none =>
    have empty : ((prior.map (·.queue) |>.getD []) : List Packet6).length = 0 := by
      simp [prior, found]
    rw [empty] at outputs
    omega
  | some original =>
    have member : original ∈ s.neighbors := List.mem_of_find?_eq_some found
    have bounded := queues original member
    have queue : ((prior.map (·.queue) |>.getD []) : List Packet6).length =
        original.queue.length := by simp [prior, found]
    rw [queue] at outputs
    have nonempty : 1 ≤ s.neighbors.length := List.length_pos_of_mem member
    have scaled := Nat.mul_le_mul_right s.config.queueCapacity nonempty
    simp only [Nat.one_mul] at scaled
    omega

theorem duplicateAddress_out (s : State) (a : Ip6) :
    (duplicateAddress s a).out.length ≤ s.out.length + 3 := by
  have removed := removeAddress_out s a
  have kept := List.length_filter_le (fun o : Output => !o.isNd)
    (emit (removeAddress s a) (.duplicate a)).out
  simp only [emit_out] at kept
  simp only [duplicateAddress]
  split_ifs
  · simp only [emit_out]
    omega
  · simp only [emit_out]
    omega

theorem dadSolicitation_out (s : State) (a : LocalAddress) (source : Ip6) :
    (dadSolicitation s a source).out.length ≤ s.out.length + 3 := by
  simp only [dadSolicitation]
  split_ifs
  all_goals first
    | exact duplicateAddress_out s a.address
    | (change s.out.length ≤ s.out.length + 3; omega)

theorem installAddress_out (s : State) (a : LocalAddress) (c : Choices)
    (multicastRa : Bool) :
    (installAddress s a c multicastRa).out.length ≤ s.out.length + 4 := by
  simp only [installAddress]
  split_ifs
  all_goals first
  | (apply (reportAssigned_out _ _).trans; simp [emit_out])
  | simp [emit_out]

theorem autonomousPrefix_out (s : State) (p : PrefixInfo)
    (authenticated multicastRa : Bool) (c : Choices) :
    (autonomousPrefix s p authenticated multicastRa c).out.length ≤ s.out.length + 4 := by
  simp only [autonomousPrefix]
  split_ifs
  all_goals try split
  all_goals try split_ifs
  all_goals first
    | exact installAddress_out _ _ _ _
    | (simp_all [emit])

theorem onLinkPrefix_out (s : State) (p : PrefixInfo) :
    (onLinkPrefix s p).out.length = s.out.length := by
  simp only [onLinkPrefix]
  split_ifs <;> rfl

theorem raOption_out (s : State) (o : NdOption)
    (authenticated multicastRa : Bool) (c : Choices) :
    (raOption s o authenticated multicastRa c).out.length ≤ s.out.length + 4 := by
  cases o with
  | prefixInfo p =>
    have h := autonomousPrefix_out (onLinkPrefix s p) p authenticated multicastRa c
    simpa only [raOption, onLinkPrefix_out] using h
  | mtu v =>
    simp only [raOption]
    split_ifs <;> simp
  | sourceLinkAddr _ => simp [raOption]
  | targetLinkAddr _ => simp [raOption]
  | redirectedHeader _ => simp [raOption]
  | unrecognized _ _ => simp [raOption]
  | malformed _ _ => simp [raOption]

theorem receiveNa_out (s : State) (m : NdMessage) (router solicited override : Bool)
    (target : Ip6) (c : Choices)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity) :
    (receiveNa s m router solicited override target c).out.length ≤
      s.out.length + s.config.queueCapacity := by
  unfold receiveNa
  split
  · omega
  · rename_i n found
    have member : n ∈ s.neighbors := List.mem_of_find?_eq_some found
    have queueBound := queues n member
    dsimp only
    generalize prepared : (if n.isRouter && !router then removeRouter s target else s) = base
    have baseOut : base.out.length = s.out.length := by
      rw [← prepared]
      split <;> rfl
    split
    · split
      · omega
      · rename_i mac supplied
        have bound := fold_packets_out (putNeighbor base
          { n with
            mac := some mac,
            isRouter := router,
            nud := if solicited then Nud.reachable else Nud.stale,
            due := base.now + base.reachableTime,
            confirmedAt := if solicited then base.now else n.confirmedAt,
            queue := [], probes := 0 }) n.queue mac
        rw [putNeighbor_out] at bound
        omega
    · split_ifs
      all_goals try simp only [putNeighbor_out]
      all_goals omega

theorem receiveRedirect_out (s : State) (ip : IpFields) (m : NdMessage)
    (target destination : Ip6) (c : Choices)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity) :
    (receiveRedirect s ip m target destination c).out.length ≤
      s.out.length + s.config.queueCapacity := by
  unfold receiveRedirect
  split
  · omega
  · dsimp only
    let base : State := { s with
      destinations := s.destinations.filter (fun d => d.address != destination) ++
        [{ address := destination, nextHop := target, lastUsed := s.now }] }
    have baseOut : base.out.length = s.out.length := rfl
    have baseConfig : base.config = s.config := rfl
    have baseQueues : ∀ n ∈ base.neighbors,
        n.queue.length ≤ base.config.queueCapacity := by
      exact queues
    change (match targetMac m c with
      | none => if target == destination then base else
          match neighbor base target with
          | some n => putNeighbor base { n with isRouter := true }
          | none => base
      | some mac => learn base target mac (if target != destination then some true else none)).out.length ≤ _
    cases supplied : targetMac m c with
    | some mac =>
      simp only
      have bound := learn_out base target mac
        (if target != destination then some true else none) baseQueues
      rw [baseOut, baseConfig] at bound
      exact bound
    | none =>
      simp only
      split_ifs
      all_goals try split
      all_goals try simp only [putNeighbor_out]
      all_goals omega

theorem receiveNs_out (s : State) (ip : IpFields) (m : NdMessage)
    (target : Ip6) (c : Choices)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity)
    (positive : 0 < s.config.queueCapacity) :
    (receiveNs s ip m target c).out.length ≤
      s.out.length + s.neighbors.length * s.config.queueCapacity +
        s.config.queueCapacity + 4 := by
  unfold receiveNs
  split
  · omega
  · rename_i a found
    split
    · have bound := dadSolicitation_out s a ip.src
      omega
    · let learned := if ip.src == unspecified then s else
        match sourceMac m c with
        | some mac => learn s ip.src mac none
        | none => s
      have learnedSafe : Safe learned s := by
        dsimp only [learned]
        split
        · exact Safe.refl _
        · split
          · exact learn_safe _ _ _ _
          · exact Safe.refl _
      have learnedOut : learned.out.length ≤
          s.out.length + s.neighbors.length * s.config.queueCapacity := by
        dsimp only [learned]
        split
        · omega
        · split
          · exact learn_out_weighted _ _ _ _ queues
          · omega
      have learnedQueues : ∀ n ∈ learned.neighbors,
          n.queue.length ≤ learned.config.queueCapacity :=
        learnedSafe.queues positive queues
      have learnedPositive : 0 < learned.config.queueCapacity := by
        rw [learnedSafe.queueCapacity]
        exact positive
      dsimp only
      split
      · change learned.out.length ≤ _
        omega
      · have sent := sendToHop_out learned
            { source := target,
              destination := if ip.src == unspecified then Link.Nd.allNodes else ip.src,
              content := .nd { body := .na false (ip.src != unspecified) (!a.anycast) target,
                               options := [.targetLinkAddr learned.config.mac.toList] } }
            (if ip.src == unspecified then Link.Nd.allNodes else ip.src)
            learnedQueues learnedPositive
        rw [learnedSafe.queueCapacity] at sent
        change (sendToHop learned
          { source := target,
            destination := if ip.src == unspecified then Link.Nd.allNodes else ip.src,
            content := .nd { body := .na false (ip.src != unspecified) (!a.anycast) target,
                             options := [.targetLinkAddr learned.config.mac.toList] } }
          (if ip.src == unspecified then Link.Nd.allNodes else ip.src)).out.length ≤ _
        omega

theorem receiveRa_out (s : State) (ip : IpFields) (m : NdMessage) (hop : Option Nat)
    (managed other : Bool) (lifetime : Nat) (reachable retrans : Option Nat)
    (authenticated : Bool) (c : Choices)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity) :
    (receiveRa s ip m hop managed other lifetime reachable retrans authenticated c).out.length ≤
      s.out.length + s.config.queueCapacity + 4 * m.options.length + 2 := by
  let existing := s.routers.any (fun r => r.address == ip.src)
  let capacity := s.config.routerCapacity
  let victim := (c.sample 9 s.routers.length).val
  let first := if lifetime > 0 && !existing && s.routers.length ≥ capacity && victim > 0 then
    match s.routers[victim - 1]? with
    | some r => removeRouter s r.address
    | none => s
    else s
  have firstOut : first.out.length = s.out.length := by
    dsimp only [first]
    split
    · split <;> rfl
    · rfl
  have firstNeighbors : first.neighbors = s.neighbors := by
    dsimp only [first]
    split
    · split <;> rfl
    · rfl
  have firstConfig : first.config = s.config := by
    dsimp only [first]
    split
    · split <;> rfl
    · rfl
  let admit := existing || first.routers.length < capacity
  let second := if lifetime = 0 then removeRouter first ip.src else if existing then
    { first with routers := first.routers.map (fun r => if r.address == ip.src then
      { r with expires := first.now + 1000 * lifetime } else r) }
    else if admit then
    { first with routers := first.routers ++ [{ address := ip.src, expires := first.now + 1000 * lifetime }] }
    else first
  have secondOut : second.out.length = first.out.length := by
    dsimp only [second]
    split_ifs <;> rfl
  have secondNeighbors : second.neighbors = first.neighbors := by
    dsimp only [second]
    split_ifs <;> rfl
  have secondConfig : second.config = first.config := by
    dsimp only [second]
    split_ifs <;> rfl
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
  have parametersOut : parameters.out.length = s.out.length := by
    change second.out.length = s.out.length
    rw [secondOut, firstOut]
  have parametersNeighbors : parameters.neighbors = s.neighbors := by
    change second.neighbors = s.neighbors
    rw [secondNeighbors, firstNeighbors]
  have parametersConfig : parameters.config = s.config := by
    change second.config = s.config
    rw [secondConfig, firstConfig]
  have parametersQueues : ∀ n ∈ parameters.neighbors,
      n.queue.length ≤ parameters.config.queueCapacity := by
    rw [parametersNeighbors, parametersConfig]
    exact queues
  let learned := match sourceMac m c with
    | some mac =>
      if (neighbor parameters ip.src).isSome ||
          parameters.routers.any (fun r => r.address == ip.src)
      then learn parameters ip.src mac (some true) else parameters
    | none => match neighbor parameters ip.src with
      | some n => putNeighbor parameters { n with isRouter := true }
      | none => parameters
  have learnedOut : learned.out.length ≤
      s.out.length + s.config.queueCapacity := by
    dsimp only [learned]
    split
    · rename_i mac supplied
      split
      · have bound := learn_out parameters ip.src mac (some true) parametersQueues
        rw [parametersOut, parametersConfig] at bound
        exact bound
      · rw [parametersOut]
        omega
    · split
      · simp only [putNeighbor_out, parametersOut]
        omega
      · rw [parametersOut]
        omega
  let options := m.options.foldl
    (fun acc o => raOption acc o authenticated (Link.Nd.isMulticast ip.dst) c) learned
  have optionsOut : options.out.length ≤ learned.out.length + 4 * m.options.length := by
    have bound := fold_out
      (fun acc o => raOption acc o authenticated (Link.Nd.isMulticast ip.dst) c)
      m.options learned 4 (fun acc o => raOption_out acc o authenticated
        (Link.Nd.isMulticast ip.dst) c)
    simpa only [options, Nat.mul_comm] using bound
  simp only [receiveRa, raOptions_eq_fold]
  change (emit (emit options (.configurationFlags managed other))
    (.parameters options.curHopLimit options.linkMtu options.reachableTime options.retransTimer)).out.length ≤ _
  simp only [emit_out]
  omega

theorem receiveNd_out (s : State) (ip : IpFields) (m : NdMessage)
    (authenticated : Bool) (c : Choices)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity)
    (positive : 0 < s.config.queueCapacity) :
    (receiveNd s ip m authenticated c).out.length ≤
      s.out.length + workReserve s + 4 * m.options.length +
        s.config.queueCapacity + 5 := by
  have neighborReserve : s.neighbors.length * s.config.queueCapacity ≤ workReserve s := by
    have scaled : s.neighbors.length * s.config.queueCapacity ≤
        (s.neighbors.length + s.delayed.length) * (s.config.queueCapacity + 1) := by
      calc
        _ ≤ s.neighbors.length * (s.config.queueCapacity + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        _ ≤ (s.neighbors.length + s.delayed.length) * (s.config.queueCapacity + 1) :=
          Nat.mul_le_mul_right _ (by omega)
    unfold workReserve
    omega
  unfold receiveNd
  split
  · omega
  · split
    · omega
    · rename_i hop managed other lifetime reachable retrans equation
      have bound := receiveRa_out s ip m hop managed other lifetime reachable retrans
        authenticated c queues
      omega
    · rename_i target equation
      have bound := receiveNs_out s ip m target c queues positive
      omega
    · rename_i router solicited override target equation
      split
      · split
        · have bound := duplicateAddress_out s target
          omega
        · omega
      · have bound := receiveNa_out s m router solicited override target c queues
        omega
    · rename_i target destination equation
      have bound := receiveRedirect_out s ip m target destination c queues
      omega

theorem receiveArp_out (s : State) (p : ArpPacket) :
    (receiveArp s p).out.length ≤ s.out.length + s.arpPending.length + 1 := by
  unfold receiveArp
  split
  · omega
  split
  · omega
  · let merge := s.arp.any fun e => e.spa == p.spa
    let targeted := s.config.ipv4.contains p.tpa
    let updated := if merge || targeted then
      { s with arp := s.arp.filter (fun e => e.spa != p.spa) ++
        [{ spa := p.spa, sha := p.sha, expires := s.now + s.config.arpTimeout }] }
      else s
    let waiting := if merge || targeted then updated.arpPending.filter (fun q => q.destination == p.spa) else []
    let base := if merge || targeted then
      { updated with arpPending := updated.arpPending.filter (fun q => q.destination != p.spa) }
      else updated
    have pending : updated.arpPending = s.arpPending := by
      dsimp only [updated]
      split <;> rfl
    have waitingBound : waiting.length ≤ s.arpPending.length := by
      dsimp only [waiting]
      split
      · rw [pending]
        exact List.length_filter_le _ _
      · simp
    have baseOut : base.out.length = s.out.length := by
      dsimp only [base, updated]
      split <;> rfl
    have emitted := fold_out (fun acc q => emit acc (.ipv4 p.sha q)) waiting base 1
      (by intro acc q; simp only [emit_out]; omega)
    have emittedBound : (waiting.foldl (fun acc q => emit acc (.ipv4 p.sha q)) base).out.length ≤
        s.out.length + s.arpPending.length := by
      rw [baseOut] at emitted
      omega
    change (if !targeted || p.op != 1 then
      waiting.foldl (fun acc q => emit acc (.ipv4 p.sha q)) base
      else emit (waiting.foldl (fun acc q => emit acc (.ipv4 p.sha q)) base)
        (.arp p.sha { p with op := 2, sha := (waiting.foldl (fun acc q => emit acc (.ipv4 p.sha q)) base).config.mac.toList, spa := p.tpa, tha := p.sha, tpa := p.spa })).out.length ≤ _
    split
    · omega
    · simp only [emit_out]
      omega

end LinkReceiveCapacity

#print axioms LinkReceiveCapacity.receiveNd_out
#print axioms LinkReceiveCapacity.receiveArp_out
