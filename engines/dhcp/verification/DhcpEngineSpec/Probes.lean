import DhcpEngineSpec

/-! RFC 2131 sections 3.1 and 4.3.1: pending address checks are live
work, not a history of repeated DISCOVER datagrams. These are checks of
the specification, not implementation refinement proofs. -/

namespace DhcpEngineSpec.Probes

private def config : ServerConfig := {
  addresses := [0xc0000201]
  pools := [{
    network := 0xc0000200
    mask := 0xffffff00
    addresses := [0xc000020a]
    defaultLease := .seconds 3600
    maximumLease := .seconds 7200 }]
  interfacePools := [(0xc0000201, 0)]
  relayPools := []
  reachableIdentifiers := [(0, [0xc0000201])]
  registeredClients := none
  addressOverrides := []
  probesDisabled := []
  renewalAuthority := []
  offerMilliseconds := 60000
  explicitDefaults := []
  recognizesHostParameter := fun _ => true
  clientParameters := []
  classParameters := []
  subnetParameters := []
  outputCapacity := 2 }

private def packet : Received := {
  message := { msgType := .discover, htype := 1, hwAddr := [2, 0, 0, 0, 0, 1], xid := 1 }
  interfaceAddress := 0xc0000201 }

private def pending : PendingOffer :=
  ⟨packet.message, packet.interfaceAddress, packet.directUnicastPossible, 0, 0xc000020a⟩

private def flood (n : Nat) : ServerState := { checks := List.replicate n pending }

private theorem config_sound : config.Sound := by
  simp [ServerConfig.Sound, config, Dhcp.durLe, onSubnet]

private theorem available_flood (n : Nat) :
    available (serverTick (flood n) 0) (clientKey packet.message) 0xc000020a = true := by
  simp [available, serverTick, flood, pending, List.any_replicate]

/-- The former DISCOVER rule prepended a pending probe without replacing
an outstanding probe for the same address. All original admission and
address-availability premises are retained here. -/
inductive UncoalescedReceive (c : ServerConfig) : ServerState → Received → ServerState → Prop where
  | discover (s : ServerState) (r : Received) (pool : Nat) (a : Dhcp.IPv4) :
      r.message.msgType = .discover → registered c r.message = true → receivePool c r = some pool →
      a ∈ offerAddresses c s r.message pool → pool ∉ c.probesDisabled →
      ¬ ((bindingFor s (clientKey r.message)).any (fun b => b.active && b.address == a) = true) →
      UncoalescedReceive c s r
        { s with
          checks := ⟨r.message, r.interfaceAddress, r.directUnicastPossible, pool, a⟩ :: s.checks
          outputs := s.outputs ++ [.checkAddress a] }

private theorem flood_member (n : Nat) :
    0xc000020a ∈ offerAddresses config (serverTick (flood n) 0) packet.message 0 := by
  simpa [offerAddresses, config, bindingFor, serverTick, flood, packet] using available_flood n

private theorem flood_receive (n : Nat) :
    UncoalescedReceive config (serverTick (flood n) 0) packet
      { flood (n + 1) with outputs := [.checkAddress 0xc000020a] } := by
  exact .discover (serverTick (flood n) 0) packet 0 0xc000020a rfl rfl rfl (flood_member n)
    (by simp [config]) (by simp [bindingFor, serverTick, flood])

/-- One old receive followed by a real output drain. Output capacity is
available at every receive, so bounding outputs alone cannot stop this run. -/
def UncoalescedSteps (r : Entropy) := Relation.ReflTransGen
  (fun s t : ServerState => s.storage = .ready ∧ ServerRoom config s ∧
    ∃ u, UncoalescedReceive config (serverTick s 0) packet u ∧
      ServerTransition config r u .drain (.output (some (.checkAddress 0xc000020a))) t)

private theorem flood_run (r : Entropy) (n : Nat) :
    UncoalescedSteps r {} (flood n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    refine .tail ih ⟨rfl, by simp [ServerRoom, config, flood], _, flood_receive n, ?_⟩
    exact .drain _ _ [] rfl (by intro bs unavailable h; cases h)

/-- A single peer and a single configured address exceed every pending
probe bound, even while every output is promptly drained. -/
theorem uncoalesced_unbounded (r : Entropy) (bound : Nat) :
    ∃ s, config.Sound ∧ UncoalescedSteps r {} s ∧ bound < s.checks.length := by
  exact ⟨flood (bound + 1), config_sound, flood_run r (bound + 1), by simp [flood]⟩

#print axioms uncoalesced_unbounded

/-- The trusted address catalog, including every configured pool. -/
def addresses (c : ServerConfig) : List Dhcp.IPv4 := c.pools.flatMap (·.addresses)

private theorem offer_mem {c : ServerConfig} {s : ServerState} {m : Message}
    {pool : Nat} {a : Dhcp.IPv4} (h : a ∈ offerAddresses c s m pool) :
    a ∈ addresses c := by
  unfold offerAddresses at h
  split at h
  · simp at h
  · rename_i p hp
    dsimp only at h
    have inPool : a ∈ p.addresses := by
      split at h
      · simp only [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at h
        exact h.2.1
      · split at h
        · simp only [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at h
          exact h.2.1
        · split at h
          · simp only [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at h
            exact h.2.1
          · exact (List.mem_filter.mp h).1
    exact List.mem_flatMap.mpr ⟨p, List.mem_of_getElem? hp, inPool⟩

/-- At most one outstanding check for any address, all from configured
pools. Repeated requests replace the live check, rather than append history. -/
def Inv (c : ServerConfig) (s : ServerState) : Prop :=
  (s.checks.map (·.address)).Nodup ∧ ∀ p ∈ s.checks, p.address ∈ addresses c

private theorem filter_inv {c : ServerConfig} {s : ServerState} (h : Inv c s)
    (f : PendingOffer → Bool) : Inv c { s with checks := s.checks.filter f } := by
  refine ⟨((List.filter_sublist (p := f) (l := s.checks)).map (·.address)).nodup h.1, ?_⟩
  intro p hp
  exact h.2 p (List.mem_filter.mp hp).1

private theorem coalesce_inv {c : ServerConfig} {s : ServerState} (h : Inv c s)
    (p : PendingOffer) (ha : p.address ∈ addresses c) :
    Inv c { s with checks := p :: s.checks.filter (fun old => old.address != p.address) } := by
  have filtered := filter_inv h (fun old => old.address != p.address)
  refine ⟨?_, ?_⟩
  · simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, filtered.1⟩
    intro member
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp member
    have := (List.mem_filter.mp hq).2
    simp [heq] at this
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ha
    · exact filtered.2 q hq

theorem inv_bound {c : ServerConfig} {s : ServerState} (h : Inv c s) :
    s.checks.length ≤ (addresses c).length := by
  have bound := h.1.length_le_of_subset (l₂ := addresses c) (by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact h.2 p hp)
  simpa only [List.length_map] using bound

theorem receive_inv {c : ServerConfig} {r : Entropy} {s t : ServerState} {p : Received}
    (h : ServerReceive c r s p t) (hs : Inv c s) : Inv c t := by
  cases h <;> first
    | exact hs
    | exact filter_inv hs _
    | apply coalesce_inv hs _; exact offer_mem (by assumption)

theorem probe_inv {c : ServerConfig} {r : Entropy} {s t : ServerState}
    {a : Dhcp.IPv4} {result : ProbeResult} (h : ServerProbe c r s a result t)
    (hs : Inv c s) : Inv c t := by
  cases h <;> first
    | exact hs
    | exact filter_inv hs _

theorem transition_inv {c : ServerConfig} {r : Entropy} {s t : ServerState}
    {a : ServerAction} {o : ServerObservation} (h : ServerTransition c r s a o t)
    (hs : Inv c s) : Inv c t := by
  cases h <;> first
    | exact hs
    | exact receive_inv (s := serverTick s 0) (by assumption) hs
    | exact probe_inv (s := serverTick s 0) (by assumption) hs

theorem run_inv {c : ServerConfig} {r : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List Dhcp.IPv4}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (h : ServerRun c r now committed unavailable actions observations s) : Inv c s := by
  induction h with
  | nil => exact ⟨by simp [serverInitial, serverTick], by simp [serverInitial, serverTick]⟩
  | append _ transition ih => exact transition_inv transition ih

/-- Every finite schedule bounds pending probes by the trusted pool
catalog. No resource refusal is added to DISCOVER processing. -/
theorem pending_bounded {c : ServerConfig} {r : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List Dhcp.IPv4}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (h : ServerRun c r now committed unavailable actions observations s) :
    s.checks.length ≤ (addresses c).length := inv_bound (run_inv h)

private theorem coalesced_receive (r : Entropy) (n : Nat) :
    ServerReceive config r (serverTick (flood n) 0) packet
      { flood 1 with outputs := [.checkAddress 0xc000020a] } := by
  have h := ServerReceive.discoverProbe (c := config) (entropy := r)
    (serverTick (flood n) 0) packet 0 0xc000020a rfl rfl rfl (flood_member n)
      (by simp [config]) (by simp [bindingFor, serverTick, flood])
  simpa [serverTick, flood, pending, List.filter_replicate] using h

/-- A retransmitted DISCOVER is still consumed and checked. Only the
duplicate retained record disappears. -/
theorem retransmit (r : Entropy) :
    ServerRun config r 0 [] [] [.receive packet, .drain, .receive packet]
      [.consumed, .output (some (.checkAddress 0xc000020a)), .consumed]
      { flood 1 with outputs := [.checkAddress 0xc000020a] } := by
  have initial : ServerRun config r 0 [] [] [] [] {} :=
    .nil config_sound (by simp [DatabaseSound])
  have first : ServerTransition config r {} (.receive packet) .consumed
      { flood 1 with outputs := [.checkAddress 0xc000020a] } :=
    .receive (coalesced_receive r 0) rfl (by decide)
  have drained : ServerTransition config r
      { flood 1 with outputs := [.checkAddress 0xc000020a] } .drain
      (.output (some (.checkAddress 0xc000020a))) (flood 1) :=
    .drain _ _ [] rfl (by intro bs unavailable h; cases h)
  have again : ServerTransition config r (flood 1) (.receive packet) .consumed
      { flood 1 with outputs := [.checkAddress 0xc000020a] } :=
    .receive (coalesced_receive r 1) rfl (by decide)
  exact .append (.append (.append initial first) drained) again

theorem old_flood_rejected (r : Entropy) (actions : List ServerAction)
    (observations : List ServerObservation) :
    ¬ ServerRun config r 0 [] [] actions observations (flood 2) := by
  intro h
  have bound := pending_bounded h
  change 2 ≤ 1 at bound
  omega

#print axioms pending_bounded
#print axioms retransmit
#print axioms old_flood_rejected

end DhcpEngineSpec.Probes
