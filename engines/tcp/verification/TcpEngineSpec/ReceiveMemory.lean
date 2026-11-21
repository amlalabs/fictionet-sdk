import TcpEngineSpec.Capacity

/-!
Receive storage at the TCP window refusal point. These facts cover arbitrary
peer text, including overlaps, duplicates, and text outside the window.
Reassembly and the unread queue share `receiveCapacity`; moving contiguous
text between them allocates no additional retained bytes.
-/

namespace TcpSpec

set_option pp.structureInstances false

def Tcb.ReceiveFits (t : Tcb) : Prop :=
  t.ready.length + t.held.length ≤ t.receiveCapacity

theorem retainText_bound (t : Tcb) (p : Segment) (fits : t.ReceiveFits) :
    (retainText t p).length ≤ t.receiveCapacity - t.ready.length := by
  unfold retainText
  apply foldl_keeps (fun held : List (Int × UInt8) => held.length ≤ t.receiveCapacity - t.ready.length)
  · intro held entry bound
    split_ifs <;> first | exact bound | exact retain_bounded _ _ _ _ _ _ bound
  · unfold Tcb.ReceiveFits at fits
    omega

theorem filter_drops_found (held : List (Int × UInt8)) (next : Int)
    (entry : Int × UInt8) (found : held.find? (fun e => e.1 == next) = some entry) :
    (held.filter (fun e => e.1 != next)).length < held.length := by
  have member := List.mem_of_find?_eq_some found
  have atNext : entry.1 = next := by simpa using List.find?_some found
  have weak := List.length_filter_le (fun e : Int × UInt8 => e.1 != next) held
  have strict : (held.filter (fun e => e.1 != next)).length ≠ held.length := by
    intro equal
    have all := List.length_filter_eq_length_iff.mp equal
    have impossible := all entry member
    simp [atNext] at impossible
  omega

/-- Every byte drained is removed from reassembly. This also holds for
    malformed duplicate positions in a supplied initial list. -/
theorem drain_storage (fuel : Nat) (next : Int) (held : List (Int × UInt8)) :
    (drain fuel next held).1.length + (drain fuel next held).2.2.length ≤ held.length := by
  induction fuel generalizing next held with
  | zero => simp [drain]
  | succ fuel ih =>
    simp only [drain]
    split
    · simp
    · rename_i entry found
      have smaller := filter_drops_found held next entry found
      have rest := ih (next + 1) (held.filter (fun e => e.1 != next))
      generalize result : drain fuel (next + 1) (held.filter (fun e => e.1 != next)) = r at *
      rcases r with ⟨bytes, after, remaining⟩
      dsimp only at *
      simp only [List.length_cons]
      omega

/-- Receiving any text preserves the combined receive-buffer bound. -/
theorem receiveText_fits (t : Tcb) (p : Segment) (fits : t.ReceiveFits) :
    (receiveText t p).1.ReceiveFits := by
  unfold receiveText
  split
  · exact fits
  · split
    · exact fits
    · have held := retainText_bound t p fits
      have drained := drain_storage
        (min (retainText t p).length
          ((t.heldFin.getD (t.rcvNext + (retainText t p).length) - t.rcvNext).toNat))
        t.rcvNext (retainText t p)
      have ready : t.ready.length ≤ t.receiveCapacity := by
        unfold Tcb.ReceiveFits at fits
        omega
      simp only [Tcb.ReceiveFits, List.length_append]
      omega

theorem receiveUrgent_fits (t : Tcb) (p : Segment) (fits : t.ReceiveFits) :
    (receiveUrgent t p).1.ReceiveFits := by
  unfold receiveUrgent
  cases p.urgent <;> dsimp
  · exact fits
  · split
    · exact fits
    · split <;> exact fits

theorem takeFin_fits (t : Tcb) (fits : t.ReceiveFits) : (takeFin t).ReceiveFits := by
  simpa [Tcb.ReceiveFits, takeFin, settleFin, enterTimeWait, apply_ite] using fits

theorem receiveFin_fits (t : Tcb) (p : Segment) (fits : t.ReceiveFits) :
    (receiveFin t p).1.ReceiveFits := by
  unfold receiveFin
  dsimp only
  split_ifs <;> first | exact takeFin_fits t fits | exact fits

theorem receiveData_fits (t : Tcb) (p : Segment) (fits : t.ReceiveFits) :
    (receiveData t p).1.ReceiveFits := by
  unfold receiveData
  dsimp only
  apply receiveFin_fits
  apply receiveText_fits
  split_ifs
  all_goals try exact receiveUrgent_fits t p fits
  all_goals
    have previous := receiveUrgent_fits t p fits
    have less := List.length_filter_le
      (fun e : Int × UInt8 => decide (e.1 <
        liftSeq t.rcvNext p.seq + (if p.syn then 1 else 0) + p.data.length))
      (receiveUrgent t p).1.held
    simp_all [Tcb.ReceiveFits]
    omega

theorem consume_fits (t : Tcb) (count : Nat) (fits : t.ReceiveFits) : (consume t count).1.ReceiveFits := by
  unfold consume
  dsimp only
  split_ifs <;> simp_all [Tcb.ReceiveFits, List.length_drop] <;> omega

/-- The present lower interface retains IP's completed return route
    verbatim. A bound for all retained state therefore needs the shared
    IP/TCP route contract, in addition to the TCP payload window. -/

theorem deliver_fits (t : Tcb) (fits : t.ReceiveFits) : (deliver t).1.ReceiveFits := by
  unfold deliver
  split_ifs <;> simp_all [Tcb.ReceiveFits, List.length_drop] <;> omega

/-- The present lower interface retains IP's completed return route
    verbatim. A bound for all retained state therefore needs the shared
    IP/TCP route contract, in addition to the TCP payload window. -/
theorem peer_route_retained (route : List Nat) :
    (step (initial {}) {} 0
      (.segment { segment := message, returnRoute := some route } 0)).1.sourceRoute =
        some route := by
  rfl

/-- The existing semantic arrival type alone cannot supply a route-storage
    bound. This is a counterexample to closing check 1 using only Fits. -/
theorem no_peer_route_bound :
    ¬∃ bound : Nat, ∀ route : List Nat,
      (Option.getD (step (initial {}) {} 0
        (.segment { segment := message, returnRoute := some route } 0)).1.sourceRoute []).length ≤ bound := by
  rintro ⟨bound, bounded⟩
  have impossible := bounded (List.replicate (bound + 1) 0)
  rw [peer_route_retained] at impossible
  simp only [Option.getD_some, List.length_replicate] at impossible
  omega

/-- Default settings meet the public run's initialization requirements. -/
theorem initial_default_valid : ValidConfig (initial {}) := by
  norm_num [ValidConfig, initial, retryDuration, boundRto, Tcb.ipOptionBytes]

/-- An arbitrary return route is admitted through the public transition
    relation from fresh, valid protocol state and empty queues. The chosen
    ISS is the engine's own source, and the reset occupies just one output
    slot, independently of the route's length. -/
theorem peer_route_public_step (src : IssSource) (pair : SocketPair) (route : List Nat) :
    ∃ next : Engine,
      EngineStep src { pair, tcb := initial {} }
        (.event (.segment { segment := message, returnRoute := some route }
          ((src.forPair pair).at 0))) .none next ∧
      next.tcb.sourceRoute = some route := by
  let before : Engine := { pair, tcb := initial {} }
  let event : Event := .segment { segment := message, returnRoute := some route }
    ((src.forPair pair).at 0)
  refine ⟨enqueue before (step before.tcb {} before.tcb.now event), ?_, ?_⟩
  · exact .event before event {} (by intro d h; cases h) rfl (.inl (.inl rfl))
      (by change 1 ≤ 256 ∧ 0 ≤ 256; decide)
  · rfl

/-- No fixed bound on route storage follows even for one public input to
    an engine initialized with valid default settings. -/
theorem no_public_peer_route_bound (src : IssSource) (pair : SocketPair) :
    ¬∃ bound : Nat, ∀ (route : List Nat) (next : Engine),
      EngineStep src { pair, tcb := initial {} }
        (.event (.segment { segment := message, returnRoute := some route }
          ((src.forPair pair).at 0))) .none next →
      (next.tcb.sourceRoute.getD []).length ≤ bound := by
  rintro ⟨bound, bounded⟩
  obtain ⟨next, step, retained⟩ := peer_route_public_step src pair (List.replicate (bound + 1) 0)
  have impossible := bounded _ next step
  rw [retained] at impossible
  simp only [Option.getD_some, List.length_replicate] at impossible
  omega

#print axioms receiveData_fits
#print axioms drain_storage
#print axioms no_peer_route_bound
#print axioms no_public_peer_route_bound

end TcpSpec
