import RfcFormTcpUniqPaws
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

/-! # Two readings with the same Window Scale have the same send state -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerNothingLeft

theorem mem_withPrefix_split (p rest : List Event) (e : Event) : (p, e) ∈ withPrefix (p ++ ([e] ++ rest)) := by
  rw [← List.append_assoc]
  refine TcpProtoSpec.SendStream.withPrefix_append_mem ?_
  rw [TcpLayerTopDataRfcRx.withPrefix_snoc]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- A segment that is processed is not an <RST> (RFC 9293 3.10.7.3 and 3.10.7.4, second check). -/
theorem processed_not_rst {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (recv : RecvOk net cfg a p x) (taken : x.d.action = .process) : x.seg.header.flags.rst = false := by
  have action := recv.action
  cases rst : x.seg.header.flags.rst with
  | false => rfl
  | true =>
    exfalso
    have synced_ : ¬ SyncedActionOk cfg a p x .process := by
      intro ok
      unfold SyncedActionOk at ok
      simp only [rst, ↓reduceIte] at ok
      repeat' split at ok
      all_goals simp_all [ChallengeOk]
    split at action
    · rw [taken] at action; cases action
    · unfold ActionOk at action
      simp only [rst, Bool.and_true, ↓reduceIte, taken, twReopenOk, synced_, Bool.true_eq_false, false_and,
        and_false, false_or, or_false, reduceCtorEq] at action
      repeat' split at action
      all_goals simp_all

/-- Two send states that agree but for the window before our SYN is acknowledged: the ACK that acknowledges it
sets the window in both. -/
structure SameButOpening (one two : SndState) : Prop where
  iss : one.iss = two.iss
  una : one.una = two.una
  nxt : one.nxt = two.nxt
  acked : one.synAcked = two.synAcked
  most : one.maxWnd = two.maxWnd
  window : one.synAcked = true → one.wnd = two.wnd ∧ one.effWnd = two.effWnd ∧ one.wnd.isSome = true

/-- One more event keeps the two send states so, once the peer's SYN is processed. -/
theorem SameButOpening.step {a₁ a₂ : Agreed} {one two : SndState} (same : SameButOpening one two)
    {q₁ q₂ : List Event} (shift : sndShiftNow a₁ q₁ = sndShiftNow a₂ q₂)
    (peer : (peerSyn q₁).map (·.seg) = (peerSyn q₂).map (·.seg)) {e : Event}
    (once : ∀ r, e = .received r → r.d.action = .process → r.seg.isInitialSyn = false) :
    SameButOpening (sndStep a₁ one (q₁, e)) (sndStep a₂ two (q₂, e)) := by
  obtain ⟨iss, nxt, una, acked, wnd₁, eff₁, most⟩ := one
  obtain ⟨_, _, _, _, wnd₂, eff₂, _⟩ := two
  obtain ⟨rfl, rfl, rfl, rfl, rfl, window⟩ := same
  dsimp only at window
  cases e with
  | sent t =>
    have first : ((peerSyn q₁).elim 0 fun r => peerWindow r.seg 0) = (peerSyn q₂).elim 0 fun r => peerWindow r.seg 0 := by
      have := congrArg (fun o => o.elim 0 fun g => peerWindow g 0) peer
      simpa only [Option.elim_map, Function.comp_def] using this
    unfold sndStep
    simp only [keepAliveForm, first]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, window⟩
  | received r =>
    unfold sndStep
    simp only [shift]
    split
    · rename_i taken
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun now => ?_⟩
      dsimp only at now ⊢
      cases was : acked with
      | true =>
        obtain ⟨rfl, rfl, some_⟩ := window was
        obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.mp some_
        refine ⟨rfl, rfl, ?_⟩
        dsimp only
        generalize (le32 una r.seg.header.ack && le32 r.seg.header.ack nxt && _ : Bool) = adopt
        cases adopt <;> rfl
      | false =>
        rw [was, Bool.false_or, Bool.and_eq_true] at now
        have reach := now.2
        rw [Bool.and_eq_true] at reach
        have low : le32 una r.seg.header.ack = true := by
          have := (TcpProtoSpec.SendStream.lt32_iff _ _).mp reach.1
          exact (TcpProtoSpec.SendStream.le32_iff _ _).mpr this.2
        simp only [reach.1, reach.2, low, Bool.not_false, Bool.and_true, Bool.true_or, ↓reduceIte,
          Option.isSome_some, and_self]
    · split
      · rename_i syn
        simp only [Bool.and_eq_true, beq_iff_eq] at syn
        rw [once r rfl syn.1.1.1] at syn
        cases syn.1.1.2
      · split
        · rename_i syn
          simp only [Bool.and_eq_true, beq_iff_eq] at syn
          rw [once r rfl syn.1.1.1] at syn
          cases syn.1.1.2
        · exact ⟨rfl, rfl, rfl, rfl, rfl, window⟩
  | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, window⟩

/-- The shift in force at the front of a log, when the two agree once both sides offered a Window Scale. -/
theorem sndShiftNow_same {a₁ a₂ : Agreed} {q₁ q₂ rest : List Event}
    (scale : windowScaleSeen (q₁ ++ rest) = true → a₁.sndShift = a₂.sndShift) (same : Uniq.ProtoRel q₁ q₂) :
    sndShiftNow a₁ q₁ = sndShiftNow a₂ q₂ := by
  unfold sndShiftNow
  rw [Uniq.handshakeSeen_protoRel same, Uniq.windowScaleSeen_protoRel same]
  cases both : handshakeSeen q₂ && windowScaleSeen q₂ with
  | false => rfl
  | true =>
    exact ite_congr rfl (fun _ => scale (Uniq.windowScaleSeen_mono _ _
      ((Uniq.windowScaleSeen_protoRel same).trans (Bool.and_eq_true_iff.mp both).2))) fun _ => rfl

/-- The same events give the same send state under both. -/
theorem sndState_same_shift {a₁ a₂ : Agreed} {p : List Event}
    (scale : windowScaleSeen p = true → a₁.sndShift = a₂.sndShift) : sndState a₁ p = sndState a₂ p := by
  suffices along : ∀ q rest, p = q ++ rest → sndState a₁ q = sndState a₂ q from along p [] (List.append_nil _).symm
  intro q
  induction q using List.reverseRecOn with
  | nil => exact fun _ _ => rfl
  | append_singleton q e ih =>
    intro rest split
    rw [List.append_assoc] at split
    rw [TcpProtoSpec.ZeroWindow.sndState_append, TcpProtoSpec.ZeroWindow.sndState_append, ih _ split]
    unfold sndStep
    simp only [sndShiftNow_same (split ▸ scale) (.inl rfl)]

/-- Two readings with the same Window Scale, once both sides offered one, give the same send state but for the
window before the ACK of our SYN: they may differ on whether the peer's SYN met an active OPEN. -/
theorem sndState_same_opening {net : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    (challenge : cfg.rfc5961Syn = true) {p₁ p₂ : List Event}
    (scale : windowScaleSeen p₁ = true → a₁.sndShift = a₂.sndShift)
    (events : ∀ pe ∈ withPrefix p₁, EventOk net cfg a₁ pe) (rel : Uniq.ProtoRel p₁ p₂) :
    SameButOpening (sndState a₁ p₁) (sndState a₂ p₂) ∨ sndState a₁ p₁ = sndState a₂ p₂ := by
  rcases rel with rfl | ⟨y₁, y₂, tail, rfl, rfl, time, bytes, arrival, act₁, act₂, queue, fin, syn⟩
  · exact .inr (sndState_same_shift scale)
  · have seg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [arrival]
    refine .inl ?_
    suffices along : ∀ q rest, tail = q ++ rest →
        SameButOpening (sndState a₁ (.received y₁ :: q)) (sndState a₂ (.received y₂ :: q)) from
      along tail [] (List.append_nil _).symm
    intro q
    induction q using List.reverseRecOn with
    | nil =>
      have empty : ∀ (a : Agreed) (y : Rx), sndState a [.received y] = SndState.init := fun a y => by
        simp [sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
      rw [empty, empty]
      exact fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩
    | append_singleton q e ih =>
      intro rest split
      rw [List.append_assoc] at split
      have rel : Uniq.ProtoRel (.received y₁ :: q) (.received y₂ :: q) :=
        .inr ⟨y₁, y₂, q, rfl, rfl, time, bytes, arrival, act₁, act₂, queue, fin, syn⟩
      rw [← List.cons_append, ← List.cons_append, TcpProtoSpec.ZeroWindow.sndState_append,
        TcpProtoSpec.ZeroWindow.sndState_append]
      refine (ih _ split).step (sndShiftNow_same (rest := [e] ++ rest) (by rwa [split, ← List.cons_append] at scale) rel)
        (Uniq.peerSyn_seg_protoRel rel) ?_
      rintro r rfl taken
      cases initial : r.seg.isInitialSyn with
      | false => rfl
      | true =>
        have event := events (.received y₁ :: q, .received r) (by
          rw [split, ← List.cons_append]; exact mem_withPrefix_split _ _ _)
        have flags : r.seg.header.flags.syn = true ∧ r.seg.header.flags.ack = false := by
          simpa [Segment.isInitialSyn, Segment.isSyn, and_comm] using initial
        have noRst := processed_not_rst event.recv_ok taken
        have acks := Uniq.second_syn_processed_acks event.recv_ok challenge
          (by simp [peerSyn, rxs, Event.rx?, act₁, syn]) flags.1 noRst taken
        rw [flags.2] at acks
        cases acks

/-- The same once our SYN is acknowledged: the two send states are one. -/
theorem sndState_same_scale {net : Network} {cfg : LocalConfig} {a₁ a₂ : Agreed}
    (challenge : cfg.rfc5961Syn = true) {p₁ p₂ : List Event}
    (scale : windowScaleSeen p₁ = true → a₁.sndShift = a₂.sndShift)
    (events : ∀ pe ∈ withPrefix p₁, EventOk net cfg a₁ pe) (rel : Uniq.ProtoRel p₁ p₂)
    (acked : (sndState a₂ p₂).synAcked = true) : sndState a₁ p₁ = sndState a₂ p₂ := by
  rcases sndState_same_opening challenge scale events rel with both | same
  · have acked₁ := both.acked.trans acked
    obtain ⟨wnd, eff, -⟩ := both.window acked₁
    obtain ⟨iss, una, nxt, past, most, -⟩ := both
    generalize sndState a₁ p₁ = one at *
    generalize sndState a₂ p₂ = two at *
    cases one; cases two
    simp_all
  · exact same

end TcpLayerNothingLeft
