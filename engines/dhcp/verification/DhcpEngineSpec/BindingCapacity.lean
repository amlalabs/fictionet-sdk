module
public import DhcpEngineSpec
public import Mathlib.Data.List.Perm.Subperm
@[expose] public section

/-! RFC 2131 sections 3.3, 4.3.1 and 4.3.4: reassignment replaces the
retired record of that address. Imported trusted records remain unlimited;
network growth is bounded by the configured address catalog. -/

namespace DhcpEngineSpec.BindingCapacity

def addresses (c : ServerConfig) (committed : List Binding) : List Dhcp.IPv4 :=
  committed.map (·.address) ++ c.pools.flatMap (·.addresses)

def Inv (c : ServerConfig) (committed : List Binding) (s : ServerState) : Prop :=
  (s.bindings.map (·.address)).Subperm (addresses c committed)

theorem tick_addresses (s : ServerState) (ms : Nat) :
    (serverTick s ms).bindings.map (·.address) = s.bindings.map (·.address) := by
  simp only [serverTick, List.map_map]
  apply List.map_congr_left
  intro b _
  dsimp only [Function.comp_apply]
  split <;> rfl

/-- A quarantined catalog address keeps its records (made inactive); an
address outside the catalog loses them. Either way no address is added. -/
theorem quarantine_addresses (s : ServerState) (a : Dhcp.IPv4) (catalog : List Dhcp.IPv4) :
    ((quarantine s a catalog).bindings.map (·.address)).Sublist
      (s.bindings.map (·.address)) := by
  unfold quarantine
  dsimp only
  split
  · rw [List.map_map]
    have same : s.bindings.map ((·.address) ∘ fun b : Binding =>
        if b.address == a then { b with active := false } else b) =
        s.bindings.map (·.address) := by
      apply List.map_congr_left
      intro b _
      dsimp only [Function.comp_apply]
      split <;> rfl
    rw [same]
  · exact List.filter_sublist.map _

theorem release_addresses (s : ServerState) (m : Message) :
    (serverRelease s m).bindings.map (·.address) = s.bindings.map (·.address) := by
  simp only [serverRelease, List.map_map]
  apply List.map_congr_left
  intro b _
  dsimp only [Function.comp_apply]
  split <;> rfl

theorem commit_inv {c : ServerConfig} {committed : List Binding} {s : ServerState}
    {request reply : Message} {pool : Nat} {duration : Dhcp.Duration} {dest : Dest}
    {capacity : Nat}
    (h : Inv c committed s) (known : reply.yiaddr ∈ addresses c committed) :
    Inv c committed (commitBinding s request reply pool duration dest capacity) := by
  let keep := fun old : Binding => old.key != clientKey request && old.address != reply.yiaddr &&
    (old.active || decide (s.bindings.length < capacity))
  have filtered : ((s.bindings.filter keep).map (·.address)).Subperm
      (s.bindings.map (·.address)) := (List.filter_sublist (p := keep)).map (·.address) |>.subperm
  have absent : reply.yiaddr ∉ (s.bindings.filter keep).map (·.address) := by
    intro member
    obtain ⟨b, hb, same⟩ := List.mem_map.mp member
    have := (List.mem_filter.mp hb).2
    simp [keep, same] at this
  apply List.subperm_iff_count.mpr
  intro a
  by_cases same : a = reply.yiaddr
  · subst a
    have zero := List.count_eq_zero_of_not_mem absent
    have positive := List.count_pos_iff.mpr known
    simp only [commitBinding, List.map_cons, List.count_cons, beq_self_eq_true, ↓reduceIte]
    change ((s.bindings.filter keep).map (·.address)).count reply.yiaddr + 1 ≤ _
    rw [zero]
    omega
  · change ((reply.yiaddr :: (s.bindings.filter keep).map (·.address)).count a) ≤ _
    simp only [List.count_cons, show (reply.yiaddr == a) = false by simp [Ne.symm same],
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact List.subperm_iff_count.mp (filtered.trans h) a

theorem binding_member {s : ServerState} {key : ClientKey} {b : Binding}
    (found : bindingFor s key = some b) : b ∈ s.bindings :=
  List.mem_of_find?_eq_some found

/-- RFC 2131 section 1.6: retiring cached history cannot remove another
client's live allocation. The selected address is already required to be
available by the ACK eligibility rules. -/
theorem live_binding_preserved {s : ServerState} {request reply : Message}
    {pool : Nat} {duration : Dhcp.Duration} {dest : Dest} {capacity : Nat} {b : Binding}
    (usable : available s (clientKey request) reply.yiaddr = true)
    (member : b ∈ s.bindings) (active : b.active = true)
    (different : b.key ≠ clientKey request) :
    b ∈ (commitBinding s request reply pool duration dest capacity).bindings := by
  have otherAddress : b.address ≠ reply.yiaddr := by
    intro same
    have conflict : s.bindings.any (fun old =>
        old.active && old.address == reply.yiaddr && old.key != clientKey request) = true :=
      List.any_eq_true.mpr ⟨b, member, by simp [active, same, different]⟩
    simp [available, conflict] at usable
  simp [commitBinding, member, different, otherAddress, active]

theorem acknowledge_known {c : ServerConfig} {committed : List Binding} {s : ServerState}
    {m : Message} {pool : Nat} (eligible : mayAcknowledge c s m pool = true)
    (h : Inv c committed s) : requestAddress m ∈ addresses c committed := by
  have old_mem : ∀ b ∈ s.bindings, b.address ∈ addresses c committed := by
    intro b member
    exact h.subset (List.mem_map.mpr ⟨b, member, rfl⟩)
  have pool_mem : ∀ p, c.pools[pool]? = some p → ∀ a ∈ p.addresses,
      a ∈ addresses c committed := by
    intro p hp a ha
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_of_getElem? hp, ha⟩)
  cases hp : c.pools[pool]? with
  | none => simp [mayAcknowledge, hp] at eligible
  | some p =>
    cases kind : requestKind m with
    | none => simp [mayAcknowledge, hp, kind] at eligible
    | some k =>
      cases k with
      | selecting server a =>
        simp only [mayAcknowledge, hp, kind, Bool.and_eq_true,
          List.contains_iff_mem] at eligible
        have member : a ∈ p.addresses := by
          exact eligible.1.2
        simpa only [requestAddress, kind] using pool_mem p hp a member
      | rebooting a =>
        cases found : bindingFor s (clientKey m) with
        | none => simp [mayAcknowledge, hp, kind, found] at eligible
        | some b =>
          simp only [mayAcknowledge, hp, kind, found, Option.any_some,
            Bool.and_eq_true, beq_iff_eq] at eligible
          have same : b.address = a := by
            exact eligible.2.2
          simpa only [requestAddress, kind, ← same] using old_mem b (binding_member found)
      | extending a =>
        cases found : bindingFor s (clientKey m) with
        | none =>
          simp [mayAcknowledge, hp, kind, found] at eligible
          have member : a ∈ p.addresses := by
            exact eligible.2.2.2
          simpa only [requestAddress, kind] using pool_mem p hp a member
        | some b =>
          by_cases same : b.address = a
          · simpa only [requestAddress, kind, ← same] using old_mem b (binding_member found)
          · simp [mayAcknowledge, hp, kind, found, same] at eligible
            have member : a ∈ p.addresses := by
              exact eligible.2.2.2
            simpa only [requestAddress, kind] using pool_mem p hp a member

theorem reply_address {c : ServerConfig} {s : ServerState} {r : Received}
    {pool : Nat} {a : Dhcp.IPv4} {kind : Dhcp.MessageType}
    {duration : Dhcp.Duration} {word : UInt32} {m : Message}
    (h : LeaseReply c s r pool a kind duration word m) : m.yiaddr = a := by
  obtain ⟨server, _, packed, _⟩ := h
  exact congrArg Message.yiaddr packed.1

theorem receive_inv {c : ServerConfig} {committed : List Binding} {entropy : Entropy}
    {s t : ServerState} {r : Received} (step : ServerReceive c entropy s r t)
    (h : Inv c committed s) : Inv c committed t := by
  cases step <;> first
    | exact h
    | exact (quarantine_addresses _ _ _).subperm.trans h
    | simpa only [Inv, release_addresses] using h
    | (apply commit_inv h
       rw [reply_address (by assumption)]
       exact acknowledge_known (by assumption) h)

theorem probe_inv {c : ServerConfig} {committed : List Binding} {entropy : Entropy}
    {s t : ServerState} {a : Dhcp.IPv4} {result : ProbeResult}
    (step : ServerProbe c entropy s a result t) (h : Inv c committed s) : Inv c committed t := by
  cases step <;> first
    | exact h
    | exact (quarantine_addresses _ _ _).subperm.trans h

theorem transition_inv {c : ServerConfig} {committed : List Binding} {entropy : Entropy}
    {s t : ServerState} {a : ServerAction} {o : ServerObservation}
    (step : ServerTransition c entropy s a o t) (h : Inv c committed s) : Inv c committed t := by
  have tick : Inv c committed (serverTick s 0) := by simpa only [Inv, tick_addresses] using h
  cases step <;> first
    | exact h
    | simpa only [Inv, tick_addresses] using h
    | exact receive_inv (by assumption) tick
    | exact probe_inv (by assumption) tick

theorem run_inv {c : ServerConfig} {entropy : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List Dhcp.IPv4}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (run : ServerRun c entropy now committed unavailable actions observations s) :
    Inv c committed s := by
  induction run with
  | nil =>
    change ((serverTick _ 0).bindings.map (·.address)).Subperm _
    rw [tick_addresses]
    exact (List.prefix_append _ _).sublist.subperm
  | append _ step ih => exact transition_inv step ih

/-- Every finite schedule bounds binding records by the trusted initial
database plus the configured pool catalog. Initial inactive duplicates
remain permitted; network input cannot accumulate further history. -/
theorem bindings_bounded {c : ServerConfig} {entropy : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List Dhcp.IPv4}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (run : ServerRun c entropy now committed unavailable actions observations s) :
    s.bindings.length ≤ committed.length + (c.pools.flatMap (·.addresses)).length := by
  have bound := (run_inv run).length_le
  simpa only [List.length_map, addresses, List.length_append] using bound

#print axioms bindings_bounded
#print axioms live_binding_preserved

end DhcpEngineSpec.BindingCapacity
