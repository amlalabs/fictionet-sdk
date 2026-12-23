import RfcFormTcpHeldRebuilt

/-! # OPEN calls in a reading and returning to LISTEN -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

theorem lastCall_some {Message α : Type} {tr : List (Entry Message)} {f : UserCall → Option α}
    {v : α} (h : lastCall tr f = some v) : ∃ t c, Entry.user t c ∈ tr ∧ f c = some v := by
  unfold lastCall at h
  obtain ⟨e, member, read⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? h)
  rw [List.mem_reverse] at member
  cases e with
  | user t c => exact ⟨t, c, member, read⟩
  | _ => cases read

/-- A record whose first event is no active OPEN never holds a TCB by an
active OPEN in any reading. -/
theorem activeOpen_false {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    (notActive : ∀ x t la b r, tl[0]? = some x → x.ev ≠ .entry (.user t (.openActive la b r)))
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) : activeOpen z.log = false := by
  cases h : activeOpen z.log
  · rfl
  · exfalso
    unfold activeOpen at h
    have latest := beq_iff_eq.mp h
    obtain ⟨t, c, member, read⟩ := lastCall_some latest
    cases c <;> simp at read
    case openActive la b r =>
      obtain ⟨x, first, eq⟩ := open_events_first reads openFirst passiveFirst k z atZ _
        (user_entry_mem (rebuilt_call_not_mem reads atZ) member) rfl
      exact notActive x t la b r first eq.symm

/-- A record whose first event is an active OPEN is never in LISTEN by a
passive OPEN in any reading. -/
theorem listens_false {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {x₀ : Tagged Message} {t₀ : Nat} {la₀ : Option Address} {b₀ : Bool} {r₀ : Option (List Nat)}
    (active : tl[0]? = some x₀) (call : x₀.ev = .entry (.user t₀ (.openActive la₀ b₀ r₀)))
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) {pre : List (Ev Message)}
    (prefix_ : pre <+: z.log) :
    lastCall (entries pre) (fun c => match c with
      | .openPassive _ => some true
      | .openActive .. => some false
      | _ => none) ≠ some true := by
  intro latest
  obtain ⟨t, c, member, read⟩ := lastCall_some latest
  cases c <;> simp at read
  case openPassive la =>
    obtain ⟨x, first, eq⟩ := open_events_first reads openFirst passiveFirst k z atZ _
      (prefix_.subset (user_entry_mem (fun m => rebuilt_call_not_mem reads atZ (prefix_.subset m))
        member)) rfl
    rw [active] at first
    obtain rfl := Option.some.inj first
    rw [call] at eq
    cases eq


/-! ## Returning to LISTEN after an active OPEN -/

/-- A connection that goes back (`relistens`) is in SYN-RECEIVED and was
opened passively. -/
theorem relistens_phase_passive {a : Agreed} {p : List Event} (h : relistens a p = true) :
    phase a p = .synReceived ∧ passiveOpen p = true := by
  unfold relistens at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2⟩

/-- An arrival a connection returns to LISTEN on is processed in
SYN-RECEIVED by a connection that sent no initial SYN (RFC 9293 §3.10.7.4,
"If this connection was initiated with a passive OPEN"). -/
theorem actionOk_toListen {net : TcpProtoSpec.Network} (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (h : ActionOk net cfg a p x) (ht : x.d.action = .toListen) :
    phase a p = .synReceived ∧ passiveOpen p = true := by
  have hnc : ∀ (act : RxAction), ChallengeOk cfg x.d.throttled act → act ≠ .toListen := by
    intro act hc hre; subst hre; unfold ChallengeOk at hc; rcases hc with h1 | ⟨-, -, h1⟩ <;> cases h1
  have hack : ∀ m sr una nxt w ak, ackAction m sr una nxt w ak ≠ .toListen := by
    intro m sr una nxt w ak hre
    unfold ackAction at hre
    repeat (first | split at hre | cases hre)
  have hns : ∀ (act : RxAction), SyncedActionOk cfg a p x act → act = .toListen →
      phase a p = .synReceived ∧ passiveOpen p = true := by
    intro act hs hre; subst hre; dsimp only [SyncedActionOk] at hs
    split at hs
    · split at hs
      · split at hs
        · exact absurd rfl (hnc _ hs)
        · cases hs
      · split at hs
        · rename_i hp; exact relistens_phase_passive (by simpa using hp)
        · cases hs
    · split at hs
      · exact absurd rfl (hnc _ hs)
      · split at hs
        · split at hs <;> cases hs
        split at hs
        · split at hs
          · rename_i hp; exact relistens_phase_passive (by simpa using hp)
          · cases hs
        · split at hs
          · cases hs
          · split at hs
            · cases hs
            · exact absurd hs (hack _ _ _ _ _ _).symm
  dsimp only [ActionOk] at h
  split at h
  · rw [ht] at h; cases h
  · cases hph : phase a p with
    | start =>
      rw [hph] at h; dsimp only at h
      split at h
      · split at h <;> (rw [ht] at h; cases h)
      · split at h
        · rw [ht] at h; cases h
        · split at h
          · rw [ht] at h
            rcases h with h | ⟨_, h⟩ <;> cases h
          · rw [ht] at h; cases h
    | synSent =>
      rw [hph] at h; dsimp only at h
      split at h
      · split at h <;> (rw [ht] at h; cases h)
      · split at h
        · split at h <;> (rw [ht] at h; cases h)
        · split at h
          · split at h <;> (rw [ht] at h; cases h)
          · split at h <;> (rw [ht] at h; rcases h with h | ⟨-, h⟩ <;> cases h)
    | synReceived | synchronized =>
      rw [hph] at h; dsimp only at h
      rcases h with ⟨-, -, -, hrest⟩ | hrest
      · exfalso
        unfold twReopenOk at hrest
        rcases hrest with ⟨-, -, -, handoff⟩ | ⟨-, timestamp⟩
        · rw [ht] at handoff; cases handoff
        · split at timestamp <;> (rw [ht] at timestamp; cases timestamp)
      · split at hrest
        · rw [ht] at hrest; split at hrest <;> cases hrest
        · split at hrest
          · rw [ht] at hrest; cases hrest
          · split at hrest
            · exact hph ▸ hns _ hrest ht
            · split at hrest
              · exact hph ▸ hns _ hrest ht
              · split at hrest
                · exact hph ▸ hns _ hrest ht
                · rcases hrest with h1 | ⟨-, -, -, -, h2⟩ | ⟨-, -, -, h3, -⟩
                  · split at h1
                    · rw [ht] at h1; cases h1
                    · rw [ht] at h1; split at h1 <;> cases h1
                  · exact absurd ht (hnc _ h2)
                  · exact hph ▸ hns _ h3 ht


theorem mem_withPrefix_split (pre : List Event) (e : Event) (rest : List Event) :
    (pre, e) ∈ withPrefix (pre ++ e :: rest) := by
  have := mem_withPrefix_of_getElem? (pre ++ e :: rest) (k := pre.length) (e := e) (by simp)
  simpa using this

theorem ourFinSeq_isSome_mono (p q : List Event) (h : (ourFinSeq p).isSome = true) :
    (ourFinSeq (p ++ q)).isSome = true := by
  unfold ourFinSeq txs at h ⊢
  rw [List.filterMap_append, List.find?_append]
  cases hp : (List.filterMap Event.tx? p).find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) with
  | none => simp [hp] at h
  | some _ => simp

/-- Once the peer's SYN is processed and this side has sent its FIN, the
connection stays synchronized. -/
theorem phase_synchronized_append (a : Agreed) {p : List Event} (hp : (peerSyn p).isSome = true)
    (hf : (ourFinSeq p).isSome = true) (q : List Event) : phase a (p ++ q) = .synchronized := by
  unfold phase
  simp [peerSyn_isSome_mono p q hp, ourFinSeq_isSome_mono p q hf]

theorem peerSyn_of_phase {a : Agreed} {p : List Event}
    (h : phase a p = .synReceived ∨ phase a p = .synchronized) : (peerSyn p).isSome = true := by
  unfold phase at h
  cases hp : (peerSyn p).isSome
  · simp only [established, hp, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> simp at h
  · rfl

/-- A connection that reopened on an arrival was in TIME-WAIT before it: the
peer's SYN processed and this side's FIN sent. -/
theorem reopen_prefix {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {B : List Event} {x : Rx}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a (B ++ [.received x]))
    (hr : x.d.action = .reopen) :
    (peerSyn B).isSome = true ∧ (ourFinSeq B).isSome = true := by
  have hev := hv.2.2.2.2.2.2.2.2.2.2 (B, .received x) (mem_withPrefix_split B _ [])
  have hrecv : RecvOk net (cfgOf secret) a B x := hev.2.2.2.2.2.2
  have hif := hrecv.2.2.2.2.2.2.2.1
  have hact : ActionOk net (cfgOf secret) a B x := by
    split at hif
    · rw [hr] at hif; cases hif
    · exact hif
  obtain ⟨-, -, tw, ph⟩ := actionOk_reopen_isInitialSyn _ _ _ _ hact hr
  refine ⟨peerSyn_of_phase ph, ?_⟩
  unfold timeWait ourFinAcked at tw
  cases hf : ourFinSeq B with
  | none => rw [hf] at tw; simp at tw
  | some _ => rfl


theorem peerSyn_snoc_of_not_received (p : List Event) (e : Event)
    (h : ∀ r, e ≠ .received r) : peerSyn (p ++ [e]) = peerSyn p := by
  unfold peerSyn rxs
  rw [List.filterMap_append, List.find?_append]
  cases e <;> first | (exact absurd rfl (h _)) | simp [Event.rx?]

theorem peerSyn_snoc_received (p : List Event) (r : Rx) :
    peerSyn (p ++ [.received r]) =
      (peerSyn p).or (if (r.seg.isSyn && r.d.action == .process) = true then some r else none) := by
  unfold peerSyn rxs
  rw [List.filterMap_append, List.find?_append]
  by_cases c : (r.seg.isSyn && r.d.action == .process) = true
  · simp only [Event.rx?, List.filterMap_cons, List.filterMap_nil, List.find?_cons, List.find?_nil, c,
      ↓reduceIte]
  · simp only [Event.rx?, List.filterMap_cons, List.filterMap_nil, List.find?_cons, List.find?_nil, c,
      Bool.false_eq_true, ↓reduceIte]

theorem ourSyns_snoc_of_not_sent (p : List Event) (e : Event) (h : ∀ x, e ≠ .sent x) :
    ourSyns (p ++ [e]) = ourSyns p := by
  rw [ourSyns_append]
  cases e <;> first | (exact absurd rfl (h _)) | simp [ourSyns, txs, Event.tx?]

/-- In a correct protocol log where no arrival is processed before this side
has sent or processed anything, every SYN this side sends before it
processes the peer's SYN is an initial <SYN> (a <SYN,ACK> needs the peer's
SYN, RFC 9293 §3.10.7.2), so the connection is not a passive one once it has
processed the peer's SYN. -/
theorem initial_syn_before_peer {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {P : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a P)
    (noStartRx : ∀ q r rest, P = q ++ .received r :: rest → r.d.action = .process →
      phase a q ≠ .start) :
    ∀ p rest, P = p ++ rest →
      (peerSyn p = none → ∀ s ∈ ourSyns p, s.isInitialSyn = true) ∧
      ((peerSyn p).isSome = true → (ourSyns p).any Segment.isInitialSyn = true) := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ _; simp [peerSyn, ourSyns, rxs, txs]
  | append_singleton p e ih =>
    intro rest hP
    have ihp := ih (e :: rest) (by rw [hP]; simp)
    have hev := hv.2.2.2.2.2.2.2.2.2.2 (p, e) (by rw [hP, List.append_assoc]; exact mem_withPrefix_split p e rest)
    rcases (show (∃ x, e = .sent x) ∨ (∃ r, e = .received r) ∨
        ((∀ r, e ≠ .received r) ∧ (∀ x, e ≠ .sent x)) by cases e <;> simp) with
      ⟨x, rfl⟩ | ⟨r, rfl⟩ | ⟨notReceived, notSent⟩
    · have peer := peerSyn_snoc_of_not_received p (.sent x) (fun _ h => by cases h)
      have syns : ourSyns (p ++ [.sent x]) = ourSyns p ++ (if x.seg.isSyn then [x.seg] else []) := by
        rw [ourSyns_append]
        cases hs : x.seg.isSyn <;> simp [ourSyns, txs, Event.tx?, hs]
      rw [peer, syns]
      refine ⟨fun none s member => ?_, fun some => ?_⟩
      · rcases List.mem_append.mp member with old | new
        · exact ihp.1 none s old
        · cases hs : x.seg.isSyn
          · rw [hs] at new; cases new
          · simp only [hs, ↓reduceIte, List.mem_singleton] at new
            subst new
            have send : SendOk net (cfgOf secret) a p x := hev.2.2.2.2.2.2
            have rules := send.2.1
            unfold SendRules at rules
            obtain ⟨-, -, -, -, -, synAck, -⟩ := rules
            unfold Segment.isInitialSyn
            unfold Segment.isSyn at hs
            cases hack : x.seg.header.flags.ack
            · simp [hs]
            · have := (synAck hs hack).1
              rw [none] at this
              cases this
      · rw [List.any_append, ihp.2 some]
        rfl
    · have syns := ourSyns_snoc_of_not_sent p (.received r) (fun _ h => by cases h)
      rw [peerSyn_snoc_received, syns]
      refine ⟨fun none => ?_, fun some => ?_⟩
      · cases hp : peerSyn p with
        | some _ => rw [hp] at none; cases none
        | none => exact ihp.1 hp
      · cases hp : peerSyn p with
        | some _ => exact ihp.2 (by rw [hp]; rfl)
        | none =>
          rw [hp] at some
          have taken : (r.seg.isSyn && r.d.action == .process) = true := by
            by_contra no
            simp [no] at some
          have process : r.d.action = .process := by simpa using (Bool.and_eq_true _ _).mp taken |>.2
          have notStart := noStartRx p r rest (by rw [hP]; simp) process
          have nonempty : ourSyns p ≠ [] := by
            intro empty
            apply notStart
            unfold phase
            simp [established, hp, empty]
          obtain ⟨s, member⟩ := List.exists_mem_of_ne_nil _ nonempty
          exact List.any_eq_true.mpr ⟨s, member, ihp.1 hp s member⟩
    · rw [peerSyn_snoc_of_not_received p e notReceived, ourSyns_snoc_of_not_sent p e notSent]
      exact ihp


theorem mem_prefixes_split {α : Type} (l₁ : List α) (a : α) (l₂ : List α) :
    (l₁, a) ∈ prefixes (l₁ ++ a :: l₂) := by
  have general : ∀ (acc : List α), (acc ++ l₁, a) ∈ prefixesAux acc (l₁ ++ a :: l₂) := by
    induction l₁ with
    | nil => intro acc; simp [prefixesAux]
    | cons b rest ih =>
      intro acc
      have := ih (acc ++ [b])
      simp only [List.append_assoc, List.singleton_append] at this
      simp only [List.cons_append, prefixesAux, List.mem_cons]
      exact Or.inr this
  simpa [prefixes] using general []

/-- Every SYN this side sends before processing the peer's SYN is an initial
`<SYN>` (`SendRules`: a `<SYN,ACK>` requires `peerSyn`). -/
theorem ourSyns_initial_of_peerSyn_none {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {P : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a P) :
    ∀ p rest, P = p ++ rest → peerSyn p = none → ∀ s ∈ ourSyns p, s.isInitialSyn = true := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ _ _; simp [ourSyns, txs]
  | append_singleton p e ih =>
    intro rest hP
    have ihp := ih (e :: rest) (by rw [hP]; simp)
    have hev := hv.2.2.2.2.2.2.2.2.2.2 (p, e) (by rw [hP, List.append_assoc]; exact mem_withPrefix_split p e rest)
    rcases (show (∃ x, e = .sent x) ∨ (∃ r, e = .received r) ∨
        ((∀ r, e ≠ .received r) ∧ (∀ x, e ≠ .sent x)) by cases e <;> simp) with
      ⟨x, rfl⟩ | ⟨r, rfl⟩ | ⟨notReceived, notSent⟩
    · have peer := peerSyn_snoc_of_not_received p (.sent x) (fun _ h => by cases h)
      have syns : ourSyns (p ++ [.sent x]) = ourSyns p ++ (if x.seg.isSyn then [x.seg] else []) := by
        rw [ourSyns_append]
        cases hs : x.seg.isSyn <;> simp [ourSyns, txs, Event.tx?, hs]
      rw [peer, syns]
      intro none s member
      rcases List.mem_append.mp member with old | new
      · exact ihp none s old
      · cases hs : x.seg.isSyn
        · rw [hs] at new; cases new
        · simp only [hs, ↓reduceIte, List.mem_singleton] at new
          subst new
          have send : SendOk net (cfgOf secret) a p x := hev.2.2.2.2.2.2
          have rules := send.2.1
          unfold SendRules at rules
          obtain ⟨-, -, -, -, -, synAck, -⟩ := rules
          unfold Segment.isInitialSyn
          unfold Segment.isSyn at hs
          cases hack : x.seg.header.flags.ack
          · simp [hs]
          · have := (synAck hs hack).1
            rw [none] at this
            cases this
    · rw [peerSyn_snoc_received, ourSyns_snoc_of_not_sent p (.received r) (fun _ h => by cases h)]
      intro none
      cases hp : peerSyn p with
      | some _ => rw [hp] at none; cases none
      | none => exact ihp hp
    · rw [peerSyn_snoc_of_not_received p e notReceived, ourSyns_snoc_of_not_sent p e notSent]
      exact ihp

/-- On an active-OPEN log where the first processed peer `SYN` marks
`r.d.activeOpen = true`, once `peerSyn` is set `passiveOpen` is `false`. -/
theorem active_open_not_passive {P : List Event}
    (synAct : ∀ q r rest, P = q ++ .received r :: rest → peerSyn q = none →
      r.seg.isSyn = true → r.d.action = .process → r.d.activeOpen = true) :
    ∀ p rest, P = p ++ rest → (peerSyn p).isSome = true → passiveOpen p = false := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ _ h; simp [peerSyn, rxs] at h
  | append_singleton p e ih =>
    intro rest hP
    have ihp := ih (e :: rest) (by rw [hP]; simp)
    rcases (show (∃ r, e = .received r) ∨ (∀ r, e ≠ .received r) by cases e <;> simp) with
      ⟨r, rfl⟩ | notReceived
    · intro some
      cases hp : peerSyn p with
      | some ps =>
        have hfp := ihp (by rw [hp]; rfl)
        unfold passiveOpen at hfp ⊢
        rw [peerSyn_snoc_received, hp]
        simpa [hp] using hfp
      | none =>
        rw [peerSyn_snoc_received, hp] at some
        have taken : (r.seg.isSyn && r.d.action == .process) = true := by
          by_contra no
          simp [no] at some
        have isSyn : r.seg.isSyn = true := (Bool.and_eq_true _ _).mp taken |>.1
        have process : r.d.action = .process := by simpa using (Bool.and_eq_true _ _).mp taken |>.2
        have hact : r.d.activeOpen = true :=
          synAct p r rest (by rw [hP]; simp) hp isSyn process
        unfold passiveOpen
        rw [peerSyn_snoc_received, hp]
        simp [taken, hact]
    · unfold passiveOpen at ihp ⊢
      rw [peerSyn_snoc_of_not_received p e notReceived]
      exact ihp

end Uniq
end HostCalls
end TcpProtoSpec
