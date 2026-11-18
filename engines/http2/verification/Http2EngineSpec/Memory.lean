import Http2EngineSpec.Capacity
import Http2EngineSpec.Progress

/-!
# Memory bound

What the engine keeps stays under limits the configuration gives, for every
sequence of inputs: nothing is assumed about which frames the peer sends, in
what order, or how often the application drains.

* Stream records, live or closed and not yet retired: at most
  `storedStreamLimit`.
* Pending output (transmissions, notices, completed field blocks): at most
  `queuedOutputLimit + 2 * (storedStreamLimit + 4)`. The part above
  `queuedOutputLimit` is the two one-time closing reports, transport loss and
  connection error, each of which names every tunnel it resets.
* Fragments of an unfinished field block: at most `queuedOutputLimit` frames
  and `fieldBlockLimit` octets.
-/

namespace Http2Spec.Interface.Memory

open Http2Spec.Interface.Capacity Http2Spec.Interface.Progress

/-! ## Stream records -/

/-- A transition that keeps the high-water marks and stores a record only
    where one was stored keeps no more records. -/
theorem stored_le (c c' : Connection) (hl : c'.localHigh = c.localHigh)
    (hr : c'.remoteHigh = c.remoteHigh)
    (h : ∀ id, c.streams id = ({} : Stream) → c'.streams id = ({} : Stream)) :
    stored c' ≤ stored c := by
  unfold stored
  rw [hl, hr]
  apply List.Nodup.length_le_of_subset ((Records.keys_nodup _ _).filter _)
  intro id member
  obtain ⟨member, kept⟩ := List.mem_filter.mp member
  have before : c.streams id ≠ ({} : Stream) := by
    simp only [bne_iff_ne, ne_eq] at kept
    exact fun erased => kept (h id erased)
  apply List.mem_filter.mpr
  refine ⟨Records.nondefault_mem_keys _ _ _ before (Records.mem_keys_le _ _ _ member), ?_⟩
  simpa only [bne_iff_ne, ne_eq] using before

theorem stored_eq (c c' : Connection) (hl : c'.localHigh = c.localHigh)
    (hr : c'.remoteHigh = c.remoteHigh) (h : c'.streams = c.streams) : stored c' = stored c := by
  unfold stored
  rw [hl, hr, h]

/-- RFC 9113 sections 5.4.1 and 8.5: the tunnels a closing report names are
    stored streams. -/
theorem tunnels_le_stored (c : Connection) :
    ((c.streams.keys (max c.localHigh c.remoteHigh)).filter fun id =>
      c.role == .server && (Lookup c id).tunnel && Active (Lookup c id).state).length ≤
      stored c := by
  unfold stored
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro id _ tunnel
  simp only [bne_iff_ne, ne_eq]
  intro erased
  have same : (Lookup c id).tunnel = (c.streams id).tunnel := by
    simp only [Lookup, apply_ite Stream.tunnel, ite_self]
  simp [same, erased] at tunnel

theorem fail_events (c : Connection) (e : ErrorCode) :
    (Fail c e).1.events.length ≤ 1 + stored c := by
  simp only [Fail, List.length_append, List.length_cons, List.length_nil, List.length_map]
  have := tunnels_le_stored c
  omega

/-! ## The budgets a step keeps -/

theorem attempted_streamLimit (o : Options) (s : State) (i : Input) :
    (attempted o s i).streamLimit = s.streamLimit := by
  have base (ch : Choice) (t : State) (j : Input) :
      (baseAdvance ch t j).streamLimit = t.streamLimit := rfl
  cases i <;>
    simp only [attempted, apply_ite State.streamLimit, Fail, base, ite_self]

theorem attempted_blockLimit (o : Options) (s : State) (i : Input) :
    (attempted o s i).blockLimit = s.blockLimit := by
  have base (ch : Choice) (t : State) (j : Input) :
      (baseAdvance ch t j).blockLimit = t.blockLimit := rfl
  cases i <;>
    simp only [attempted, apply_ite State.blockLimit, Fail, base, ite_self]

theorem advance_limits (o : Options) (s : State) (i : Input) :
    (advance o s i).outputLimit = s.outputLimit ∧
    (advance o s i).streamLimit = s.streamLimit ∧
    (advance o s i).blockLimit = s.blockLimit := by
  refine ⟨advance_limit o s i, ?_, ?_⟩
  · unfold advance
    split
    · rw [sweep_streamLimit]
      simp only [proposed]
      split
      · split <;> rfl
      · exact attempted_streamLimit o s i
    · rfl
  · unfold advance
    split
    · rw [sweep_blockLimit]
      simp only [proposed]
      split
      · split <;> rfl
      · exact attempted_blockLimit o s i
    · rfl

/-- The descriptors one closing report can add: a notice for every stored
    stream, the error notice, and at most three transmissions. -/
def slack (s : State) : Nat := s.streamLimit + 4

/-- Closing reports still to come: one for transport loss and one for a
    connection error. -/
def credit (s : State) : Nat :=
  (if s.engine.transportClosed then 0 else slack s) +
    (if s.engine.failure.isSome then 0 else slack s)

theorem credit_le (s : State) : credit s ≤ 2 * slack s := by
  unfold credit
  split <;> split <;> omega

/-- Every piece of state the budgets cover. -/
structure Bounded (s : State) : Prop where
  streams : stored s.engine ≤ s.streamLimit
  output : outputWork s + credit s ≤ s.outputLimit + 2 * slack s
  fragments : s.fragments.length ≤ s.outputLimit
  octets : (s.fragments.map fragmentSize).sum ≤ s.blockLimit

/-- A result that passed the budget test is bounded. -/
theorem bounded_of_fits (s t : State) (fit : fits s t = true)
    (ol : t.outputLimit = s.outputLimit) (sl : t.streamLimit = s.streamLimit)
    (bl : t.blockLimit = s.blockLimit) : Bounded t := by
  have fit := fits_descriptors s t fit
  simp only [descriptorsFit, Bool.and_eq_true, decide_eq_true_eq] at fit
  refine ⟨by rw [sl]; exact fit.1.1.2, ?_, by rw [ol]; exact fit.1.2, by rw [bl]; exact fit.2⟩
  have := credit_le t
  have : slack t = slack s := by simp [slack, sl]
  rw [ol]
  omega

/-- RFC 9113 section 10.5: the connection error for a peer input that does
    not fit keeps the stream table, drops the unsent queue and any fragments,
    and reports once. -/
theorem bounded_overflowed (s : State) (h : Bounded s) (live : s.engine.failure = none)
    (open_ : s.engine.transportClosed = false) (rejected : Option (Nat × Nat) := none) :
    Bounded (overflowed s rejected) := by
  have events := fail_events s.engine .enhanceYourCalm
  have before := h.output
  simp only [credit, live, open_, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at before
  refine ⟨h.streams, ?_, by simp [overflowed], by simp [overflowed]⟩
  have kept : (if s.prefaceDrained then [] else s.wire.take 1).length ≤ 1 := by
    split
    · simp
    · simp only [List.length_take]; omega
  have streams := h.streams
  simp only [overflowed, outputWork, credit, Fail, slack, List.length_append, List.length_cons,
    List.length_nil, List.length_map, Option.isSome_some, ↓reduceIte] at events before ⊢
  omega

/-! ## Inputs that are neither local calls nor chosen by the peer

The clock, the round-trip estimate, the SETTINGS timer, transport loss and
the two reader failures. Each either changes nothing the budgets count, or is
one of the two closing reports. -/

/-- What the kernel does for these inputs. -/
noncomputable def kernel (c : Connection) : Input → Option (Output × Connection)
  | .tick ms => some (Advance {} c (.tick ms))
  | .rttEstimate ms => some ({}, { c with rtt := ms })
  | .settingsTimeout => some (Advance {} c .settingsTimeout)
  | .transportLost => some (Advance {} c .transportLost)
  | .decoderError e => some (Advance {} c
      (.connectionError (if codeValid e then e else .internalError)))
  | .compressionFailure => some (Advance {} c (.connectionError .compressionError))
  | _ => none

/-- The kernel result changes nothing the budgets count. -/
def Quiet (c : Connection) (r : Output × Connection) : Prop :=
  r.1.wire = [] ∧ r.1.events = [] ∧ r.1.processFields = false ∧
    r.2.streams = c.streams ∧ r.2.localHigh = c.localHigh ∧ r.2.remoteHigh = c.remoteHigh ∧
    r.2.transportClosed = c.transportClosed ∧ r.2.failure.isSome = c.failure.isSome

theorem kernel_cases (c : Connection) (i : Input) (r : Output × Connection)
    (h : kernel c i = some r) :
    Quiet c r ∨ (c.failure = none ∧ ∃ e, r = Fail c e) ∨
      (c.failure = none ∧ c.transportClosed = false ∧ r = TransportLost c) := by
  by_cases live : c.failure = none
  · cases i <;> simp only [kernel, Option.some.injEq, reduceCtorEq] at h <;> subst h
    · simp only [Advance, live, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [live]⟩
    · simp only [Advance, live, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      split
      · exact .inr (.inl ⟨trivial, _, rfl⟩)
      · exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [Advance, live, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      split
      · exact .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rename_i open_
        exact .inr (.inr ⟨trivial, by simpa using open_, rfl⟩)
    · simp only [Advance, live, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact .inr (.inl ⟨trivial, _, rfl⟩)
    · simp only [Advance, live, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact .inr (.inl ⟨trivial, _, rfl⟩)
  · have failed : c.failure.isSome = true := by
      cases hf : c.failure with
      | none => exact absurd hf live
      | some _ => rfl
    left
    cases i <;> simp only [kernel, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      first
        | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | (simp only [Advance, failed, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem keptLe (w : List Transmission) (A B : Prop) [Decidable A] [Decidable B] :
    (if A then (if B then w.take 1 else []) else w).length ≤ w.length := by
  split
  · split
    · simp only [List.length_take]; omega
    · simp
  · exact Nat.le_refl _

private theorem filtLe (C : Prop) [Decidable C] (p : Transmission → Bool)
    (L : List Transmission) : (if C then L.filter p else L).length ≤ L.length := by
  split
  · exact List.length_filter_le _ _
  · exact Nat.le_refl _

/-- How the interface queues a kernel result for these inputs: nothing of
    the old queues is duplicated, and nothing else is added. -/
theorem assembled (o : Options) (s : State) (i : Input) (r : Output × Connection)
    (h : kernel s.engine i = some r) :
    (attempted o s i).engine.streams = r.2.streams ∧
    (attempted o s i).engine.localHigh = r.2.localHigh ∧
    (attempted o s i).engine.remoteHigh = r.2.remoteHigh ∧
    (attempted o s i).engine.transportClosed = r.2.transportClosed ∧
    (attempted o s i).engine.failure.isSome = r.2.failure.isSome ∧
    (attempted o s i).wire.length ≤ s.wire.length + r.1.wire.length ∧
    (attempted o s i).events.length = s.events.length + r.1.events.length ∧
    (attempted o s i).processFields.length =
      s.processFields.length + (if r.1.processFields then 1 else 0) ∧
    ((attempted o s i).fragments = [] ∨ (attempted o s i).fragments = s.fragments) := by
  obtain ⟨out, c'⟩ := r
  cases i <;> simp only [kernel, Option.some.injEq, reduceCtorEq] at h
  case rttEstimate =>
    cases h
    simp only [attempted, baseAdvance, rejectedHead, headerRange, List.append_nil]
    simp [enqueue]
    refine ⟨keptLe _ _ _, ?_⟩
    by_cases ht : s.engine.transportClosed = true <;>
      by_cases hb : s.engine.block = none <;> simp [ht, hb]
    cases s.engine.failure <;> simp
  all_goals
    simp only [attempted, baseAdvance, rejectedHead, headerRange, List.append_nil, h]
    simp [enqueue]
  all_goals first | refine ⟨?_, ?_, ?_⟩ | refine ⟨?_, ?_⟩
  all_goals first
    | exact keptLe _ _ _
    | exact Nat.add_le_add (keptLe _ _ _) ((filtLe _ _ _).trans (by simp))
    | (split <;> rfl)
    | (by_cases ht : c'.transportClosed = true <;>
        by_cases hb : c'.block = none <;> simp [ht, hb]
       cases c'.failure <;> simp)

theorem transportLost_stored (c : Connection) : stored (TransportLost c).2 ≤ stored c := by
  apply stored_le c (TransportLost c).2 rfl rfl
  intro id erased
  have idle : Active (Lookup c id).state = false := by
    simp only [Lookup, erased]
    split_ifs <;> rfl
  simp [transportLost_stream, idle, erased]

theorem transportLost_events (c : Connection) :
    (TransportLost c).1.events.length ≤ 1 + stored c := by
  simp only [TransportLost, List.length_append, List.length_cons, List.length_nil,
    List.length_map]
  have := tunnels_le_stored c
  omega

/-- The clock, the round-trip estimate, the SETTINGS timer, transport loss
    and reader failures keep every budget: each is quiet or is one of the
    two closing reports. -/
theorem bounded_ungated (o : Options) (s : State) (i : Input) (r : Output × Connection)
    (h : kernel s.engine i = some r) (b : Bounded s) : Bounded (attempted o s i) := by
  obtain ⟨streams, lh, rh, closed, failed, wire, events, fields, fragments⟩ := assembled o s i r h
  have ol := attempted_limit o s i
  have sl := attempted_streamLimit o s i
  have bl := attempted_blockLimit o s i
  have same : stored (attempted o s i).engine = stored r.2 := stored_eq _ _ lh rh streams
  have before := b.output
  have kept := b.streams
  have frag : (attempted o s i).fragments.length ≤ s.outputLimit ∧
      ((attempted o s i).fragments.map fragmentSize).sum ≤ s.blockLimit := by
    rcases fragments with e | e
    · simp [e]
    · rw [e]; exact ⟨b.fragments, b.octets⟩
  refine ⟨?_, ?_, by rw [ol]; exact frag.1, by rw [bl]; exact frag.2⟩
  · rw [sl, same]
    rcases kernel_cases s.engine i r h with q | ⟨-, e, rfl⟩ | ⟨-, -, rfl⟩
    · rw [stored_eq _ _ q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.1]; exact kept
    · exact kept
    · exact (transportLost_stored s.engine).trans kept
  · rw [ol]
    simp only [outputWork, credit, slack, sl, closed, failed] at before ⊢
    rcases kernel_cases s.engine i r h with q | ⟨live, e, rfl⟩ | ⟨live, open_, rfl⟩
    · obtain ⟨w, ev, pf, -, -, -, tc, fl⟩ := q
      simp only [w, ev, pf, tc, fl, List.length_nil, Nat.add_zero, Bool.false_eq_true,
        ↓reduceIte] at wire events fields ⊢
      omega
    · have reported := fail_events s.engine e
      have two : (Fail s.engine e).1.wire.length = 2 := rfl
      have none : (Fail s.engine e).1.processFields = false := rfl
      have shut : (Fail s.engine e).2.transportClosed = true := rfl
      have dead : (Fail s.engine e).2.failure.isSome = true := rfl
      simp only [two, none, shut, dead, live, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] at wire events fields before ⊢
      omega
    · have reported := transportLost_events s.engine
      have empty : (TransportLost s.engine).1.wire.length = 0 := rfl
      have none : (TransportLost s.engine).1.processFields = false := rfl
      have shut : (TransportLost s.engine).2.transportClosed = true := rfl
      have same : (TransportLost s.engine).2.failure = s.engine.failure := rfl
      simp only [empty, none, shut, same, live, open_, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero] at wire events fields before ⊢
      omega

/-! ## Every step -/

/-- The engine's own retirement only removes records. -/
theorem bounded_sweep (t : State) (b : Bounded t) : Bounded (sweep t) := by
  refine ⟨?_, b.output, b.fragments, b.octets⟩
  refine (stored_le t.engine (sweep t).engine rfl rfl ?_).trans b.streams
  intro id erased
  simp [sweep_stream, erased]

theorem proposed_streamLimit (o : Options) (s : State) (i : Input) :
    (proposed o s i).streamLimit = s.streamLimit := by
  simp only [proposed]
  split
  · split <;> rfl
  · exact attempted_streamLimit o s i

theorem proposed_blockLimit (o : Options) (s : State) (i : Input) :
    (proposed o s i).blockLimit = s.blockLimit := by
  simp only [proposed]
  split
  · split <;> rfl
  · exact attempted_blockLimit o s i

/-- A drain removes one entry of its queue and adds nothing. -/
theorem bounded_drained (s t : State) (b : Bounded s) (engine : t.engine = s.engine)
    (wire : t.wire.length ≤ s.wire.length) (events : t.events.length ≤ s.events.length)
    (fields : t.processFields.length ≤ s.processFields.length)
    (fragments : t.fragments = [] ∨ t.fragments = s.fragments)
    (ol : t.outputLimit = s.outputLimit) (sl : t.streamLimit = s.streamLimit)
    (bl : t.blockLimit = s.blockLimit) : Bounded t := by
  have before := b.output
  have frag : t.fragments.length ≤ s.outputLimit ∧
      (t.fragments.map fragmentSize).sum ≤ s.blockLimit := by
    rcases fragments with e | e
    · simp [e]
    · rw [e]; exact ⟨b.fragments, b.octets⟩
  refine ⟨by rw [engine, sl]; exact b.streams, ?_, by rw [ol]; exact frag.1,
    by rw [bl]; exact frag.2⟩
  simp only [outputWork, credit, slack, engine, sl, ol] at before ⊢
  omega

private theorem settled_fragments (s : State) :
    (settled s).fragments = [] ∨ (settled s).fragments = s.fragments := by
  simp only [settled]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- Every step keeps every budget, whatever the input and whatever the
    receiver chooses. -/
theorem step_bounded (o : Options) (s : State) (i : Input) (b : Bounded s) :
    Bounded (advance o s i) := by
  by_cases accepted : admitted o s i = true
  swap
  · simp only [advance, accepted, Bool.false_eq_true, ↓reduceIte]; exact b
  by_cases localCall : i.localSubmission = true
  · simp only [advance, accepted, ↓reduceIte]
    apply bounded_sweep
    have fit : fits s (proposed o s i) = true := by
      exact admitted_fits o s i localCall accepted
    exact bounded_of_fits s _ fit (proposed_limit o s i) (proposed_streamLimit o s i)
      (proposed_blockLimit o s i)
  by_cases peer : i.peerDriven = true
  · simp only [advance, accepted, ↓reduceIte]
    apply bounded_sweep
    simp only [proposed, peer, Bool.true_and]
    by_cases fit : fits s (attempted o s i) = true
    · simp only [fit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bounded_of_fits s _ fit (attempted_limit o s i) (attempted_streamLimit o s i)
        (attempted_blockLimit o s i)
    · simp only [fit, Bool.not_false, ↓reduceIte]
      split
      · rename_i live
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at live
        exact bounded_overflowed s b live.1 live.2 _
      · exact b
  cases i <;> simp only [Input.localSubmission, Input.peerDriven, not_true_eq_false,
    reduceCtorEq] at localCall peer
  case drainWire =>
    rw [(drainWire_step o s).2]
    apply bounded_sweep
    -- The SETTINGS stamps are not part of the bound.
    have drained := bounded_drained s
      { settled s with wire := s.wire.drop 1, prefaceDrained := true } b rfl (by simp)
      (Nat.le_refl _) (Nat.le_refl _) (settled_fragments s) rfl rfl rfl
    exact ⟨drained.streams, drained.output, drained.fragments, drained.octets⟩
  case drainEvent =>
    rw [(drainEvent_step o s).2]
    apply bounded_sweep
    exact bounded_drained s _ b rfl (Nat.le_refl _) (by simp) (Nat.le_refl _)
      (settled_fragments s) rfl rfl rfl
  case drainFields =>
    rw [(drainFields_step o s).2]
    apply bounded_sweep
    exact bounded_drained s _ b rfl (Nat.le_refl _) (Nat.le_refl _) (by simp)
      (settled_fragments s) rfl rfl rfl
  all_goals
    simp only [advance, accepted, ↓reduceIte]
    apply bounded_sweep
    simp only [proposed, Input.peerDriven, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact bounded_ungated o s _ _ rfl b

/-! ## Whole runs -/

/-- The constructor's state is within every budget. -/
theorem start_bounded (cfg : Config) (s : State) (started : cfg.start = some s) :
    Bounded s ∧ s.outputLimit = cfg.queuedOutputLimit ∧
      s.streamLimit = cfg.storedStreamLimit ∧ s.blockLimit = cfg.fieldBlockLimit := by
  unfold Config.start initial at started
  split at started
  · rename_i valid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    injection started with hs
    subst hs
    refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
    · have empty : (∅ : Std.ExtTreeMap Nat Stream).keys = [] :=
        Std.ExtTreeMap.keys_eq_nil_iff.mpr rfl
      simp [stored, Initial, Records.keys, empty]
    · have := credit_le
        { engine := { Initial cfg.role cfg.ours with
            rtt := cfg.rttMilliseconds
            settingsDelay := cfg.settingsProcessingMilliseconds
            reservedLimit := cfg.reservedStreamLimit
            settingsLimit := cfg.outstandingSettingsLimit }
          authorities := cfg.authorities
          outputLimit := cfg.queuedOutputLimit
          blockLimit := cfg.fieldBlockLimit
          streamLimit := cfg.storedStreamLimit
          receiveLimit := cfg.receiveBufferLimit
          outputByteLimit := cfg.queuedOutputByteLimit
          wire := [.frame (.settings false ((Entries cfg.role cfg.ours).map protocolSetting))] }
      simp only [outputWork, List.length_cons, List.length_nil] at this ⊢
      omega
    · simp
    · simp
  · cases started

/-- Any sequence of inputs, each with any receiver choices. -/
theorem run_bounded (s : State) (calls : List (Options × Input)) (b : Bounded s) :
    Bounded (localRun s calls) := by
  induction calls generalizing s with
  | nil => exact b
  | cons call rest ih => exact ih _ (step_bounded call.1 s call.2 b)

theorem run_limits (s : State) (calls : List (Options × Input)) :
    (localRun s calls).outputLimit = s.outputLimit ∧
    (localRun s calls).streamLimit = s.streamLimit ∧
    (localRun s calls).blockLimit = s.blockLimit := by
  induction calls generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons call rest ih =>
    have step := advance_limits call.1 s call.2
    have tail := ih (advance call.1 s call.2)
    exact ⟨tail.1.trans step.1, tail.2.1.trans step.2.1, tail.2.2.trans step.2.2⟩

/-- RFC 9113 sections 5.1.2 and 10.5: after any inputs at all, the stored
    stream records are within the configured limit. -/
theorem run_stream_bound (cfg : Config) (s : State) (started : cfg.start = some s)
    (calls : List (Options × Input)) :
    stored (localRun s calls).engine ≤ cfg.storedStreamLimit := by
  obtain ⟨b, -, sl, -⟩ := start_bounded cfg s started
  have r := (run_bounded s calls b).streams
  rw [(run_limits s calls).2.1, sl] at r
  exact r

/-- RFC 9113 section 10.5: after any inputs at all, pending output is within
    the configured budget plus the two closing reports. -/
theorem run_output_bound (cfg : Config) (s : State) (started : cfg.start = some s)
    (calls : List (Options × Input)) :
    outputWork (localRun s calls) ≤
      cfg.queuedOutputLimit + 2 * (cfg.storedStreamLimit + 4) := by
  obtain ⟨b, ol, sl, -⟩ := start_bounded cfg s started
  have r := (run_bounded s calls b).output
  simp only [slack, (run_limits s calls).1, (run_limits s calls).2.1, ol, sl] at r
  omega

/-- RFC 9113 sections 4.3 and 10.5.1: after any inputs at all, the fragments
    of an unfinished field block are within the configured count and octets. -/
theorem run_fragment_bound (cfg : Config) (s : State) (started : cfg.start = some s)
    (calls : List (Options × Input)) :
    (localRun s calls).fragments.length ≤ cfg.queuedOutputLimit ∧
    ((localRun s calls).fragments.map fragmentSize).sum ≤ cfg.fieldBlockLimit := by
  obtain ⟨b, ol, -, bl⟩ := start_bounded cfg s started
  have r := run_bounded s calls b
  have limits := run_limits s calls
  exact ⟨by rw [← ol, ← limits.1]; exact r.fragments, by rw [← bl, ← limits.2.2]; exact r.octets⟩

/-- The budgets hold at every state an engine meeting the obligations can
    reach, with nothing assumed about its inputs. -/
theorem reachable_bounded {σ : Type} (e : Engine σ) (h : Obligations e) (cfg : Config) (s : σ)
    (reachable : e.Reachable cfg s) :
    Bounded (e.view s) ∧ (e.view s).outputLimit = cfg.queuedOutputLimit ∧
      (e.view s).streamLimit = cfg.storedStreamLimit ∧
      (e.view s).blockLimit = cfg.fieldBlockLimit := by
  induction reachable with
  | start s started =>
    have view := h.start cfg
    rw [started] at view
    exact start_bounded cfg (e.view s) view.symm
  | step s input _ ih =>
    obtain ⟨options, -, advanced⟩ := h.step cfg s input ‹_›
    rw [← advanced]
    have limits := advance_limits options (e.view s) input
    exact ⟨step_bounded options (e.view s) input ih.1, limits.1.trans ih.2.1,
      limits.2.1.trans ih.2.2.1, limits.2.2.trans ih.2.2.2⟩

/-- Memory bound, for every engine that meets the obligations: at every
    reachable state the stored stream records, the pending output and the
    fragments of an unfinished field block are within limits the
    configuration gives. Nothing is assumed about the peer or the caller. -/
theorem memory_bound {σ : Type} (e : Engine σ) (h : Obligations e) (cfg : Config) (s : σ)
    (reachable : e.Reachable cfg s) :
    stored (e.view s).engine ≤ cfg.storedStreamLimit ∧
    outputWork (e.view s) ≤ cfg.queuedOutputLimit + 2 * (cfg.storedStreamLimit + 4) ∧
    (e.view s).fragments.length ≤ cfg.queuedOutputLimit ∧
    ((e.view s).fragments.map fragmentSize).sum ≤ cfg.fieldBlockLimit := by
  obtain ⟨b, ol, sl, bl⟩ := reachable_bounded e h cfg s reachable
  refine ⟨by rw [← sl]; exact b.streams, ?_, by rw [← ol]; exact b.fragments,
    by rw [← bl]; exact b.octets⟩
  have out := b.output
  simp only [slack, ol, sl] at out
  omega

/-! ## The former transition was not bounded -/

/-- A stream the peer has open, and room for one pending descriptor. -/
def tight : State := {
  engine := {
    role := .server
    prefaceReceived := true
    remoteHigh := 1
    streams := .arbitrary fun id => if id = 1 then { state := .opened } else {} }
  outputLimit := 1 }

/-- RFC 9113 sections 4.2 and 6.3: a PRIORITY frame of the wrong length is a
    stream error, answered with RST_STREAM and reported. The former
    transition queued both although only one descriptor fits; the corrected
    one fails the connection with ENHANCE_YOUR_CALM instead. -/
theorem former_size_error_exceeds :
    outputWork (attempted {} tight (.frameSizeError 1 .priority)) = 2 ∧
    tight.outputLimit = 1 ∧
    (advance {} tight (.frameSizeError 1 .priority)).engine.failure = some .enhanceYourCalm := by
  exact ⟨rfl, rfl, rfl⟩

#print axioms step_bounded
#print axioms run_stream_bound
#print axioms run_output_bound
#print axioms run_fragment_bound
#print axioms reachable_bounded
#print axioms memory_bound
#print axioms former_size_error_exceeds

end Http2Spec.Interface.Memory
