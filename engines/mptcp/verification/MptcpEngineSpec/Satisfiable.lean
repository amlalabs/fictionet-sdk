import MptcpEngineSpec
import MptcpProtoSpec.Encode

/-!
# A witness for the MPTCP interface operations

`MptcpEngine.Interface.obligations_of_spec` meets the whole `Obligations`
structure with the spec's own engine, given a codec that meets
`CodecObligations` and an entropy service that meets
`RandomSourceHardToGuess`. This file supplies both, so the witness carries no
hypothesis:

* the codec reads with the protocol spec's `decode` and constructs the canonical
  bytes for every value with an encoding meeting every sender rule (`encChoice`);
* the entropy service for `d` key draws has one equally likely seed for each
  choice of `d` keys and `d` nonces (`Seed d`), and draw `n` reads the seed's
  `n`-th key and nonce (`source`). RFC 8684 §3.1: "The key MUST be hard to
  guess": whatever a guesser does with the keys before draw `n` and with every
  nonce, it hits key `n` for at most one seed in 2^64 (`hardToGuess`).

`satisfiable` witnesses `Interface.Obligations` for every configuration and
draw count. That structure does not require `ConformsExecution`, and its
entropy field is attached to the provider's availability test at every draw,
including retries. An exhausted active open reports failure; an exhausted
listener refuses the SYN. Full execution conformance remains separate from
this local interface witness. The examples exercise the interface operations: the source's keys
differ between seeds, a guess at the first key hits exactly one seed in 2^64
when there is one draw, the engine takes an RFC 8684 §3.1 Figure 4 SYN as a
segment with its MP_CAPABLE, and it writes the MP_TCPRST that refuses an
unknown-token JOIN (RFC 8684 §3.2).
-/

namespace MptcpEngine.Interface.Satisfiable

open MptcpSpec MptcpSpec.Interface MptcpEngine MptcpEngine.Interface

/-- `UInt64` is `Fin (2 ^ 64)`. -/
def uint64Equiv : UInt64 ≃ Fin (2 ^ 64) where
  toFun x := x.toFin
  invFun f := UInt64.ofFin f
  left_inv _ := rfl
  right_inv _ := rfl

/-- `UInt32` is `Fin (2 ^ 32)`. -/
def uint32Equiv : UInt32 ≃ Fin (2 ^ 32) where
  toFun x := x.toFin
  invFun f := UInt32.ofFin f
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype UInt64 := Fintype.ofEquiv _ uint64Equiv.symm
instance : Fintype UInt32 := Fintype.ofEquiv _ uint32Equiv.symm

theorem card_uint64 : Fintype.card UInt64 = 2 ^ 64 := by
  rw [Fintype.card_congr uint64Equiv, Fintype.card_fin]

theorem card_uint32 : Fintype.card UInt32 = 2 ^ 32 := by
  rw [Fintype.card_congr uint32Equiv, Fintype.card_fin]

/-! ## The codec -/

/-- Canonical RFC wire construction, with no choice of an existential witness. -/
def encChoice : Encoder := MptcpSpec.encode

theorem codec : CodecObligations decode encChoice := MptcpSpec.codecObligations

/-- The actual protocol primitives, rather than uninterpreted crypto calls. -/
def crypto : MptcpSpec.Interface.Crypto :=
  { sha256 := MptcpSpec.sha256, hmacSha256 := MptcpSpec.hmacSha256 }

theorem protocol_satisfiable : MptcpSpec.Interface.Obligations decode encChoice crypto where
  toCodecObligations := codec
  toCryptoObligations := { sha256 := fun _ => rfl, hmacSha256 := fun _ _ => rfl }

/-! ## The entropy service -/

/-- A seed for `d` draws: the `d` keys and `d` nonces it gives. -/
abbrev Seed (d : Nat) := Fin d → UInt64 × UInt32

/-- Draw `n` reads its `n`-th key and nonce. Past the `d` protected key
draws the provider refuses the draw, so its placeholder value is never used. -/
def source (d : Nat) (x : Seed d) : RandomSource where
  keys n := if h : n < d then (x ⟨n, h⟩).1 else 0
  nonces n := if h : n < d then (x ⟨n, h⟩).2 else 0
  keyAvailable n := decide (n < d)

/-- Every seed, each once: the seeds are equally likely. -/
noncomputable def seeds (d : Nat) : List (Seed d) := (Finset.univ : Finset (Seed d)).toList

theorem length_filter_toList {α : Type} (s : Finset α) (p : α → Bool) :
    (s.toList.filter p).length = (s.filter fun x => p x = true).card := by
  rw [Finset.card_def, Finset.filter_val, ← Finset.coe_toList s, Multiset.filter_coe,
    Multiset.coe_card]
  simp

theorem card_seed (d : Nat) : Fintype.card (Seed d) = (2 ^ 64 * 2 ^ 32) ^ d := by
  simp [Fintype.card_prod, card_uint64, card_uint32]

/-- Two seeds that are in the guessing set of draw `n` and agree on every
nonce and on every key but the `n`-th are the same seed: the guess fixes the
`n`-th key from the others. -/
theorem guess_injective (d n : Nat) (hn : n < d)
    (guess : (Nat → Option UInt64) → (Nat → UInt32) → UInt64) (x y : Seed d)
    (hx : guess (fun i => if i < n then some ((source d x).keys i) else none)
      (source d x).nonces = (source d x).keys n)
    (hy : guess (fun i => if i < n then some ((source d y).keys i) else none)
      (source d y).nonces = (source d y).keys n)
    (hnonce : ∀ i, (x i).2 = (y i).2) (hkey : ∀ i : Fin d, i.val ≠ n → (x i).1 = (y i).1) :
    x = y := by
  have hprefix : (fun i => if i < n then some ((source d x).keys i) else none) =
      (fun i => if i < n then some ((source d y).keys i) else none) := by
    funext i
    by_cases hi : i < n
    · have hid : i < d := lt_trans hi hn
      simp only [hi, ↓reduceIte, source, hid, ↓reduceDIte]
      rw [hkey ⟨i, hid⟩ (Nat.ne_of_lt hi)]
    · simp [hi]
  have hnonces : (source d x).nonces = (source d y).nonces := by
    funext i
    simp only [source]
    split
    · rw [hnonce]
    · rfl
  have hk : (x ⟨n, hn⟩).1 = (y ⟨n, hn⟩).1 := by
    have h1 : (source d x).keys n = (source d y).keys n := by
      rw [← hx, ← hy, hprefix, hnonces]
    simpa [source, hn] using h1
  funext i
  refine Prod.ext ?_ (hnonce i)
  by_cases hi : i.val = n
  · have : i = ⟨n, hn⟩ := Fin.ext hi
    subst this
    exact hk
  · exact hkey i hi

/-- RFC 8684 §3.1, "The key MUST be hard to guess": the source over `seeds d`
meets `RandomSourceHardToGuess` for its `d` draws. -/
theorem keysUnpredictable (d : Nat) : keysHardToGuess (seeds d) d
    (fun x => (source d x).keys) (fun x => (source d x).nonces) := by
  unfold keysHardToGuess
  refine ⟨?_, ?_⟩
  · intro h
    have : (Finset.univ : Finset (Seed d)) = ∅ := Finset.toList_eq_nil.mp h
    exact (Finset.univ_nonempty (α := Seed d)).ne_empty this
  · intro n hn guess
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    let P : Seed (m + 1) → Bool := fun x =>
      guess (fun i => if i < n then some ((source (m + 1) x).keys i) else none)
        (source (m + 1) x).nonces == (source (m + 1) x).keys n
    let f : Seed (m + 1) → (Fin (m + 1) → UInt32) × ({i : Fin (m + 1) // i.val ≠ n} → UInt64) :=
      fun x => (fun i => (x i).2, fun i => (x i.1).1)
    have hcard : (Finset.univ.filter fun x => P x = true).card ≤
        Fintype.card ((Fin (m + 1) → UInt32) × ({i : Fin (m + 1) // i.val ≠ n} → UInt64)) := by
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, P,
        beq_iff_eq] at hx hy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      exact guess_injective (m + 1) n hn guess x y hx hy (fun i => congrFun h1 i)
        (fun i hi => congrFun h2 ⟨i, hi⟩)
    have hsub : Fintype.card {i : Fin (m + 1) // i.val ≠ n} = m := by
      have : Fintype.card {i : Fin (m + 1) // i.val ≠ n} =
          Fintype.card {i : Fin (m + 1) // i ≠ ⟨n, hn⟩} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
          constructor
          · intro h he; exact h (congrArg Fin.val he)
          · intro h he; exact h (Fin.ext he))
      rw [this, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      simp
    have htarget : Fintype.card ((Fin (m + 1) → UInt32) × ({i : Fin (m + 1) // i.val ≠ n} → UInt64)) =
        (2 ^ 32) ^ (m + 1) * (2 ^ 64) ^ m := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hsub, Fintype.card_fin,
        card_uint32, card_uint64]
    change ((seeds (m + 1)).filter P).length * 2 ^ 64 ≤ (seeds (m + 1)).length
    rw [seeds, length_filter_toList, Finset.length_toList, Finset.card_univ, card_seed]
    calc (Finset.univ.filter fun x => P x = true).card * 2 ^ 64
        ≤ (2 ^ 32) ^ (m + 1) * (2 ^ 64) ^ m * 2 ^ 64 :=
          Nat.mul_le_mul_right _ (htarget ▸ hcard)
      _ = (2 ^ 64 * 2 ^ 32) ^ (m + 1) := by
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring

/-- Every key the provider makes available is within the proved entropy
budget. Exhaustion is observed by both opening paths before they draw. -/
theorem hardToGuess (d : Nat) : RandomSourceHardToGuess (seeds d) d (source d) :=
  ⟨keysUnpredictable d, (by intro seed _ n h; simpa [source] using h),
    (by intro seed _ other _ n; rfl)⟩

/-! ## The witness -/

/-- The spec's own engine with this codec and entropy service. -/
noncomputable def impl (d : Nat) :
    Impl State TcpSpec.Tcb TcpSpec.Effect (Host State TcpSpec.Tcb (Seed d)) (Seed d) :=
  specImpl decode encChoice (seeds d) (source d)

/-- Every field of the local interface structure holds together, including
the availability bound on entropy. Full execution conformance is separate. -/
theorem satisfiable (c : Config) (d : Nat) : Obligations c d (impl d) :=
  obligations_of_spec codec c d (seeds d) (source d) (hardToGuess d)

/-- Both complete local interface structures hold together. This assertion
does not replace the separate full-execution conformance requirement. -/
theorem local_interfaces_satisfiable (c : Config) (d : Nat) :
    MptcpSpec.Interface.Obligations decode encChoice crypto ∧
      MptcpEngine.Interface.Obligations c d (impl d) :=
  ⟨protocol_satisfiable, satisfiable c d⟩

/-- The same engine with distinct TCP state, effect and host types. The
views unwrap their representations; they contain no protocol decisions. -/
noncomputable def abstractImpl (d : Nat) :
    Impl State (ULift TcpSpec.Tcb) (ULift TcpSpec.Effect)
      (ULift (Host State (ULift TcpSpec.Tcb) (Seed d))) (Seed d) :=
  let base := impl d
  let parts : Parts State (ULift TcpSpec.Tcb) (ULift TcpSpec.Effect) (Seed d) :=
    { start := base.start
      step := base.step
      view := base.view
      receive := fun sub => base.receive (sub.view ULift.down)
      send := base.send
      progress := fun sub after => base.progress (sub.view ULift.down) after.down
      openSocket := fun config passive time => ⟨base.openSocket config passive time⟩
      tcp := fun t ch time e =>
        let r := base.tcp t.down ch time e
        (⟨r.1⟩, r.2.map ULift.up)
      tcpView := ULift.down
      effectView := ULift.down
      route := base.route
      liveKeys := base.liveKeys
      seeds := base.seeds
      entropy := base.entropy }
  { toParts := parts
    empty := ⟨{}⟩
    host := fun h time x => ⟨parts.hostOf h.down time x⟩
    hostView := ULift.down }

/-- Every obligation also holds with representations distinct from the
TCP spec's records and the host record. -/
theorem abstract_satisfiable (c : Config) (d : Nat) : Obligations c d (abstractImpl d) := by
  have h := satisfiable c d
  refine
    { start := h.start
      step := fun _ _ _ _ _ _ _ _ _ _ => rfl
      receiveSound := fun sub seg r hr => h.receiveSound (sub.view ULift.down) seg r hr
      receiveIgnored := fun sub seg hi => h.receiveIgnored (sub.view ULift.down) seg hi
      receiveComplete := fun sub seg hi => h.receiveComplete (sub.view ULift.down) seg hi
      sendSound := h.sendSound
      sendComplete := h.sendComplete
      progress := fun sub after => h.progress (sub.view ULift.down) after.down
      openSocket := h.openSocket
      tcp := ?_
      routeJoin := h.routeJoin
      routeEstablished := h.routeEstablished
      routeOpen := h.routeOpen
      liveKeys := h.liveKeys
      entropy := h.entropy
      empty := rfl
      host := fun _ _ _ => rfl }
  intro t ch time e
  simp [Parts.tcpResult, abstractImpl, impl, specImpl, specParts, Function.comp_def]

#print axioms codec
#print axioms protocol_satisfiable
#print axioms local_interfaces_satisfiable
#print axioms hardToGuess
#print axioms satisfiable
#print axioms abstract_satisfiable
#print axioms startOpen_draw_bound
#print axioms receiveSyn_draw_bound
#print axioms MptcpSpec.removeAddr_encodes
#print axioms Parts.remove_too_long
#print axioms removeAddr_fits
#print axioms Step.live
#print axioms retire_noncesHeld
#print axioms receiveJoinSyn_liveCount
#print axioms startJoin_at_capacity
#print axioms startJoin_collision_reserves
#print axioms tick_after_closed
#print axioms pathFor_fresh_ge_next
#print axioms startJoin_liveCount
#print axioms Parts.join_busy
#print axioms refuseJoinSyn_no_allocation
#print axioms MptcpEngine.Examples.full_refusal_exact
#print axioms MptcpEngine.Examples.full_refusal_rejects_unacknowledged
#print axioms MptcpEngine.Interface.Examples.refused_syn_ack_required
#print axioms retire_reset_fresh
#print axioms drain_then_tick
#print axioms Impl.deliver_accounted
#print axioms Parts.advertise_invalid_address
#print axioms tcpStepWith_ordinary
#print axioms Obligations.drain_step
#print axioms Obligations.host_drain

/-! ## Not vacuous -/

namespace Examples

/-- An actual open produces a SYN request, whose copied output is consumed
when the driver takes the host queues. The incarnation and path survive. -/
theorem consumed_open_output (tuple : Tuple) :
    let seed : Seed 1 := fun _ => (7, 0)
    let opened := startOpen (source 1 seed) (Initial {} []) tuple
    let produced := (impl 1).deliver { conns := [(seed, opened)] } 0 opened.output
    let taken := (impl 1).host produced 0 .drain
    opened.output.length = 1 ∧
      taken.conns.map (fun e => (e.2.phase, e.2.keyDraw, e.2.paths.length, e.2.output)) =
        [(.synSent, 1, 1, [])] ∧ taken.toTcp = [] ∧ taken.toApp = [] := by
  let seed : Seed 1 := fun _ => (7, 0)
  let opened := startOpen (source 1 seed) (Initial {} []) tuple
  let produced := (impl 1).deliver { conns := [(seed, opened)] } 0 opened.output
  have hc : produced.conns = [(seed, opened)] := (Impl.deliver_conns (impl 1) 0 _ _).1
  change opened.output.length = 1 ∧
    ((impl 1).hostOf produced 0 .drain).conns.map
      (fun e => (e.2.phase, e.2.keyDraw, e.2.paths.length, e.2.output)) =
        [(.synSent, 1, 1, [])] ∧
    ((impl 1).hostOf produced 0 .drain).toTcp = [] ∧
    ((impl 1).hostOf produced 0 .drain).toApp = []
  dsimp only [Parts.hostOf]
  rw [hc]
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms consumed_open_output

private def duplicateState : TcpSpec.Tcb :=
  { state := .established, sndUna := 100, sndNext := 101, sndWindow := 1000,
    rcvNext := 1000, rcvWindow := 1000, maxRcvRight := 2000,
    outstanding := [{ start := 100, data := [7] }], congestion := { duplicateAcks := 2 } }

private def signalingAck : TcpSpec.Segment :=
  { header := { seq := 1000, ack := 100, window := 1000, flags := { ack := true } },
    options := [.unknown 30 [0x50]] }

-- The ordinary TCP step demonstrates the former premature fast recovery.
example : (TcpSpec.step duplicateState {} 0
    (.segment { segment := signalingAck } 0)).1.congestion.fastRecovery = true := by
  decide +kernel

-- The MPTCP binding preserves the outstanding original transmission and
-- emits only the ordinary path acknowledgment for the same accepted ACK.
theorem signaling_ack_does_not_recover : (tcpStepWith duplicateState {} 0 (.segment { segment := signalingAck } 0)).1.congestion.duplicateAcks = 2 ∧
    (tcpStepWith duplicateState {} 0 (.segment { segment := signalingAck } 0)).1.congestion.fastRecovery = false ∧
    (tcpStepWith duplicateState {} 0 (.segment { segment := signalingAck } 0)).2 = [.pathAck 100] := by
  have hi : ¬ EventIgnored (.segment { segment := signalingAck } 0) := by
    simp [EventIgnored, arrivalOf, SegmentIgnored, rawOptions, optionBytes, signalingAck,
      tcpFlags, mptcpKind, decode, stCapable, stJoin, stDss, stAddAddr, stRemoveAddr, stPrio]
  have ha : TcpAccepts duplicateState {} 0 (.segment { segment := signalingAck } 0) := by
    unfold TcpAccepts SegmentAccepts SynchronizedAccepts SynchronizedSeqAccepts
    simp only [duplicateState, signalingAck, TcpSpec.advance,
      Bool.false_eq_true, and_false, ↓reduceIte]
    decide +kernel
  simp only [tcpStepWith, ite_eq_right_of_eq_false _ _ (eq_false hi), signalingStep?, ha]
  norm_num [duplicateState, signalingAck, optionsOf, congestionOptionsEligible,
    tcpFlags, rawOptions, optionBytes, mptcpKind, decode, stCapable, stJoin,
    stDss, stAddAddr, stRemoveAddr, stPrio, ofWire]
  decide +kernel

#print axioms signaling_ack_does_not_recover

private def dssAck : TcpSpec.Segment :=
  { signalingAck with options := [.unknown 30 [0x20, 1, 0, 0, 0, 0]] }

-- RFC 8684 section 3.4.1: a DSS-only duplicate still participates in TCP
-- loss recovery; the exception does not suppress every MPTCP ACK.
example : (tcpStepWith duplicateState {} 0 (.segment { segment := dssAck } 0)).1.congestion.fastRecovery = true := by
  have hc : congestionOptionsEligible (optionsOf (tcpFlags dssAck) (rawOptions dssAck)) = true := by
    decide +kernel
  have hs : signalingStep? duplicateState {} 0 (.segment { segment := dssAck } 0) = none := by
    simp only [signalingStep?, hc, Bool.true_eq_false, and_false, ↓reduceIte]
  have hi : ¬ EventIgnored (.segment { segment := dssAck } 0) := by
    rintro ⟨p, hp, b, hb, err, hd, _⟩
    simp only [arrivalOf, Option.some.injEq] at hp
    subst p
    have hb' : b = [30, 8, 0x20, 1, 0, 0, 0, 0] := by
      simpa [rawOptions, optionBytes, dssAck, signalingAck, mptcpKind] using hb
    subst b
    change (Except.ok (.dss { dataAck := some (.short 0) }) : Except DecodeError MptcpSpec.MptcpOption) = .error err at hd
    cases hd
  rw [tcpStepWith_ordinary _ _ _ _ hi hs]
  decide +kernel

-- The former oversized command cannot be admitted at any state or time.
example (random : RandomSource) (state : State) (path : Nat) :
    ¬ Allowed random state (.remove path (List.replicate 38 0)) := by
  intro admitted
  have limit := admitted.2.1
  simp at limit

-- An empty IPv4 address is rejected even if its other fields are supplied.
example (random : RandomSource) (state : State) (path : Nat) :
    ¬ Allowed random state (.advertise path { addrId := 0, addr := .v4 [], port := none }) := by
  intro admitted
  have length := admitted.1
  simp [IpAddr.Valid] at length

-- The codec's own limit is usable: all 37 identifiers survive encoding. Such
-- an option fills the 40 option octets, so it leaves no room for TCP's
-- timestamps.
example : Encodes ⟨false, true, false⟩ (.removeAddr (List.replicate 37 0))
    ([30, 40, 0x40] ++ List.replicate 37 0) :=
  removeAddr_encodes _ _ (by decide) (by decide)

-- RFC 8684 Appendix A: the engine admits 27 identifiers, which fit the 30
-- octets beside TCP's timestamps, and refuses 28.
example : ∃ other : Bytes, 10 ≤ other.length ∧
    EncodesOptions ⟨false, true, false⟩ [.removeAddr (List.replicate 27 0)]
      [[30, 30, 0x40] ++ List.replicate 27 0] other :=
  removeAddr_fits _ _ (by decide) (by decide)

example (random : RandomSource) (state : State) (path : Nat) :
    ¬ Allowed random state (.remove path (List.replicate 28 0)) := by
  intro admitted
  exact absurd admitted.2.1 (by decide)

-- The same service accepts an available protected draw and really starts
-- an MPTCP open; exhaustion is not implemented by refusing all opens.
example (tuple : Tuple) :
    let opened := startOpen (source 1 (fun _ => (7, 0))) (Initial {} []) tuple
    opened.phase = .synSent ∧ opened.keyDraw = 1 ∧ opened.localKey = 7 ∧
    opened.output.any (fun
      | .transmit packet => packet.syn && packet.options.any (fun
          | .capable (.synV1 ..) => true
          | _ => false)
      | _ => false) = true := ⟨rfl, rfl, rfl, rfl⟩

-- No entropy is available, so an initial open cannot install the source's
-- zero placeholder or advertise MP_CAPABLE.
example (seed : Seed 0) (tuple : Tuple) :
    (startOpen (source 0 seed) (Initial {} []) tuple).phase = .closed ∧
    (startOpen (source 0 seed) (Initial {} []) tuple).keyDraw = 0 ∧
    (startOpen (source 0 seed) (Initial {} []) tuple).output = [.failed] :=
  ⟨rfl, rfl, rfl⟩

-- A colliding last protected key is consumed once. The retry observes
-- exhaustion and reports failure rather than installing an unprotected key.
example (tuple : Tuple) :
    let random := source 1 (fun _ => (7, 0))
    let pending := startOpen random (Initial {} [7]) tuple
    pending.keyDraw = 1 ∧ pending.pendingOpen = some tuple ∧
    (tick random pending).keyDraw = 1 ∧ (tick random pending).pendingOpen = none ∧
    (tick random pending).output = [.failed] := ⟨rfl, rfl, rfl, rfl, rfl⟩

-- The keys differ between seeds: two seeds give different first keys.
example : (source 1 fun _ => (0, 0)).keys 0 ≠ (source 1 fun _ => (1, 0)).keys 0 := by decide

-- With one draw there are 2^96 seeds, and the guess "the first key is 0"
-- hits exactly the 2^32 seeds whose key is 0: one seed in 2^64.
example : Fintype.card (Seed 1) = 2 ^ 96 := by rw [card_seed]; norm_num
example : (Finset.univ.filter fun x : Seed 1 => (source 1 x).keys 0 = 0).card = 2 ^ 32 := by
  have e : {x : Seed 1 // (source 1 x).keys 0 = 0} ≃ UInt32 :=
    { toFun := fun x => (x.1 0).2
      invFun := fun v => ⟨fun _ => (0, v), rfl⟩
      left_inv := fun x => by
        obtain ⟨x, hx⟩ := x
        apply Subtype.ext
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp only [source, Nat.lt_one_iff, ↓reduceDIte] at hx
        exact Prod.ext hx.symm rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, card_uint32]

-- RFC 8684 §3.1 Figure 4: a SYN with MP_CAPABLE (v1, H) beside an MSS option.
private def synSegment : TcpSpec.Segment :=
  { header := { seq := 1000, flags := { syn := true } },
    options := [.mss 1460, .unknown 30 [1, 1]] }

private def tuple : Tuple := ⟨⟨.v4 [192, 0, 2, 2], 443⟩, ⟨.v4 [192, 0, 2, 1], 1234⟩⟩

-- An exhausted passive open remains a listener and sends only a refusal.
example (seed : Seed 0) :
    let r : MptcpEngine.Segment := {
      path := 0, tuple, syn := true, ack := false, seq := 0,
      options := [.capable (.synV1 1 ⟨false, false, 1⟩)] }
    let next := receiveSyn (source 0 seed) { Initial {} [] with phase := .listen } r
    next.phase = .listen ∧ next.keyDraw = 0 ∧ next.paths = [] ∧
    next.output.any (fun | .opened .. => true | _ => false) = false ∧
    next.output.any (fun | .transmit packet => packet.rst | _ => false) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- The host opens a real listener while keeping its socket in a distinct type.
example (d : Nat) :
    let engine := abstractImpl d
    (engine.hostView (engine.host engine.empty 0 (.socket tuple {} true))).sockets =
      [⟨tuple, ULift.up (socketTcb {} true 0), none⟩] := rfl

-- TCP enters SYN-SENT and emits effects in its own type on an active open.
example (d : Nat) :
    let r := (abstractImpl d).tcp ⟨socketTcb {} false 0⟩ {} 0 (.activeOpen 100 false)
    r.1.down.state = .synSent ∧ r.2.isEmpty = false := by
  have he : ¬ EventIgnored (.activeOpen 100 false) := by simp [EventIgnored, arrivalOf]
  change (tcpStepWith (socketTcb {} false 0) {} 0 (.activeOpen 100 false)).1.state = .synSent ∧
    ((tcpStepWith (socketTcb {} false 0) {} 0 (.activeOpen 100 false)).2.map ULift.up).isEmpty = false
  simp only [tcpStepWith, he, ↓reduceIte]
  decide

-- The engine takes the SYN as a segment that carries the MP_CAPABLE.
theorem receive_syn (d : Nat) (sub : Subflow TcpSpec.Tcb) : (impl d).receive sub synSegment =
    some (segmentOf sub synSegment [.capable (.synV1 1 ⟨false, false, 1⟩)]) := by
  have hraw : rawOptions synSegment = [[30, 4, 1, 1]] := by decide
  have hdec : decode (tcpFlags synSegment) [30, 4, 1, 1] =
      .ok (.capable (.synV1 1 ⟨false, false, 1⟩)) := by decide
  have hof : ofWire (.capable (.synV1 1 ⟨false, false, 1⟩)) =
      some (.capable (.synV1 1 ⟨false, false, 1⟩)) := by decide
  have hc : ¬ ∃ b ∈ rawOptions synSegment, ∃ e, decode (tcpFlags synSegment) b = .error e ∧
      ¬ CapableErrorReaction (tcpFlags synSegment) e .ignoreOption := by
    rintro ⟨b, hb, e, he, -⟩
    rw [hraw, List.mem_singleton] at hb
    subst hb
    rw [hdec] at he
    cases he
  change receiveWith decode sub synSegment = _
  unfold receiveWith
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
  simp only [hraw, List.filterMap_cons, hdec, hof, List.filterMap_nil]

example (d : Nat) (sub : Subflow (ULift TcpSpec.Tcb)) : (abstractImpl d).receive sub synSegment =
    some (segmentOf (sub.view ULift.down) synSegment [.capable (.synV1 1 ⟨false, false, 1⟩)]) :=
  receive_syn d (sub.view ULift.down)

#print axioms receive_syn

-- RFC 8684 §3.2: the engine writes the MP_TCPRST that refuses an
-- unknown-token JOIN.
example (d : Nat) : ((impl d).send (refusalSegment tuple)).isSome := by
  exact (satisfiable {} d).sendComplete _ ⟨_, refusal_sendWire tuple⟩

end Examples

end MptcpEngine.Interface.Satisfiable
