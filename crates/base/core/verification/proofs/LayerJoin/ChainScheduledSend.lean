module
public import LayerJoin.Reach
public import LayerJoin.Effect.ChainEmit
@[expose] public section

open Aeneas Aeneas.Std Result fictionet_core

namespace Machines.Calls

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}

/-- A no-offer lower prepare advances just the lower state and carries its
internal deferrals into the chain history. The upper state, its history and
the outer reservation are framed by the original chain. -/
theorem chain_lower_prepare_none
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api : Api L Q A} {bound : Nat} {back : Rf → Bl → Prop}
    {backMid : Ur → Ab → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {inside : L → U64 → Prop} {arrivalOk : Bl → Prop}
    {headerEvidence : Option (L → Prop)}
    {fillsLo : Option (Rq → Nat)} (lawful : Lawful lo api bound back backMid lowerInv sizedMid sizedDown okT inside arrivalOk headerEvidence (fills := fillsLo))
    {state : layer.Chain L U Rq' Rq N} {tick : U64} {lower : L}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv state history)
    (idle : lo.LayerInst.prepare state.lower tick = ok (none, lower)) :
    ∃ nextHistory, GrownOnly (inside state.lower tick) (callTime tick) history nextHistory ∧
      ChainInv lo up lowerInv upperInv { state with lower } nextHistory := by
  obtain ⟨lowerHistory, upperHistory, loInv, upInv, linked, belowsEq, cameEq, downsEq,
    outsEq, abovesEq, losts, deferrals⟩ := inv
  obtain ⟨offer, written, _, prepared, grown, kept, _⟩ := lawful.prepare tick timeOk loInv
  rw [idle] at prepared
  simp only [ok.injEq, Prod.mk.injEq] at prepared
  obtain ⟨rfl, rfl⟩ := prepared
  obtain ⟨nextHistory, grownChain, linked, belowsEq, cameEq, downsEq, outsEq, abovesEq,
    losts, deferrals⟩ :=
    chain_grown grown (GrownOnly.refl (P := False) (now := callTime tick) upperHistory)
      linked belowsEq cameEq downsEq outsEq abovesEq losts deferrals
  exact ⟨nextHistory, grownChain.mono (fun reason => reason.resolve_right id),
    _, _, kept, upInv, linked, belowsEq, cameEq, downsEq, outsEq, abovesEq, losts, deferrals⟩

/-- A scheduled upper writeback that grows only its internal history
leaves the lower work and prior reservation in place. -/
theorem chain_upper_writeback
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {state : layer.Chain L U Rq' Rq N} {upper : U} {now : Nat} {reason : Prop}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (inv : ChainInv lo up lowerInv upperInv state history)
    (writeback : ∀ prior, upperInv state.upper prior →
      ∃ next, GrownOnly reason now prior next ∧ upperInv upper next) :
    ∃ nextHistory, GrownOnly reason now history nextHistory ∧
      ChainInv lo up lowerInv upperInv { state with upper } nextHistory := by
  obtain ⟨lowerHistory, upperHistory, loInv, upInv, linked, belowsEq, cameEq, downsEq,
    outsEq, abovesEq, losts, deferrals⟩ := inv
  obtain ⟨next, grown, kept⟩ := writeback upperHistory upInv
  obtain ⟨nextHistory, grownChain, linked, belowsEq, cameEq, downsEq, outsEq, abovesEq,
    losts, deferrals⟩ :=
    chain_grown (GrownOnly.refl (P := False) (now := now) lowerHistory) grown
      linked belowsEq cameEq downsEq outsEq abovesEq losts deferrals
  exact ⟨nextHistory, grownChain.mono (fun why => why.resolve_left id),
    lowerHistory, next, loInv, kept, linked, belowsEq, cameEq, downsEq,
    outsEq, abovesEq, losts, deferrals⟩

/-- Replay an actual upper emission and its lower wrap at the same tick.
The lower layer's own prepare is outside this scheduled operation. -/
theorem chain_scheduled_upper_emit
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedUp : Rq' → Nat → Prop} {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {insideLower : L → U64 → Prop} {insideUpper : U → U64 → Prop}
    {arrivalLower : Bl → Prop} {arrivalUpper : Ab → Prop}
    {fillsLo : Option (Rq → Nat)} (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower (fills := fillsLo))
    {fillsUp : Option (Rq' → Nat)} (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper (fills := fillsUp))
    {s : layer.Chain L U Rq' Rq N} {tick : U64}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    {upperPrepared upperWritten : U} {lowerPrepared lowerWritten : L}
    {unit : layer.Header Rq} {outer : layer.Header Rd}
    {room payload assembled frame : Slice U8}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv s history)
    (prepared : up.LayerInst.prepare s.upper tick = ok (some unit, upperPrepared))
    (roomLen : room.length = unit.len.val)
    (emitted : up.LayerInst.emit upperPrepared tick room = ok (upperWritten, payload))
    (header : lo.LayerInst.header s.lower unit.requested = ok (.Now outer, lowerPrepared))
    (headerFits : outer.len.val ≤ assembled.length)
    (payloadMatches : assembled.val.drop outer.len.val = payload.val)
    (wrapped : lo.LayerInst.wrap lowerPrepared tick unit.requested assembled = ok (lowerWritten, frame)) :
    ∃ beforeSend, GrownOnly (insideUpper s.upper tick) (callTime tick) history beforeSend ∧
      ChainInv lo up lowerInv upperInv
        { s with lower := lowerWritten, upper := upperWritten, pending := .Nothing }
        (beforeSend ++ [.down (.unit outer.requested (pad outer.least.val frame.val))]) := by
  obtain ⟨lowerHistory, upperHistory, lowerLive, upperLive, linked, below, cameEq,
    down, out, above, lost, deferrals⟩ := inv
  obtain ⟨upperOffer, upperState, _, ranPrepare, grewUpper, _, output⟩ :=
    upperLaws.prepare tick timeOk upperLive
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranPrepare.symm.trans prepared)
  obtain ⟨_, sized, canEmit, _⟩ := output unit rfl
  obtain ⟨upperOut, actualPayload, ranEmit, payloadLen, upperAfter⟩ := canEmit room roomLen
  obtain ⟨upperEq, payloadEq⟩ := Library.ok_pair_inj (ranEmit.symm.trans emitted)
  subst upperOut
  subst actualPayload
  obtain ⟨lowerOffer, lowerState, ranHeader, _, _, output, _⟩ := lowerLaws.header unit.requested lowerLive
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranHeader.symm.trans header)
  obtain ⟨_, _, canWrap, _⟩ := output outer rfl
  have sizedPayload : sizedMid unit.requested (assembled.length - outer.len.val) := by
    have length := congrArg List.length payloadMatches
    rw [List.length_drop] at length
    change assembled.length - outer.len.val = payload.length at length
    rwa [length, payloadLen]
  obtain ⟨lowerOut, actualFrame, ranWrap, _, _, _, lowerAfter⟩ :=
    canWrap tick timeOk assembled headerFits sizedPayload
  obtain ⟨lowerEq, frameEq⟩ := Library.ok_pair_inj (ranWrap.symm.trans wrapped)
  subst lowerOut
  subst actualFrame
  obtain ⟨beforeSend, grew, linked', below', cameEq', down', out', above', lost', deferrals'⟩ :=
    chain_grown (GrownOnly.refl (P := False) (now := callTime tick) lowerHistory) grewUpper
      linked below cameEq down out above lost deferrals
  refine ⟨beforeSend, grew.mono (fun why => why.resolve_left id), ?_⟩
  exact chain_record_forwarded_unit unit.requested payload.val outer.requested
    (pad outer.least.val frame.val) linked' below' cameEq' down' out' above' lost' deferrals'
    (by simpa only [payloadMatches] using lowerAfter) upperAfter

/-- The scheduled send starts at the upper prepare and accepts only the
room and assembled packet that agree with the component writes. -/
def scheduledUpperSend
    (lower : layer.Layer L Rq Rd N) (upper : layer.Layer U Rq' Rq N)
    (s : layer.Chain L U Rq' Rq N) (tick : U64) (room assembled : Slice U8) :
    Result (Option (layer.Chain L U Rq' Rq N × List U8)) := do
  let (offer, upperPrepared) ← upper.prepare s.upper tick
  match offer with
  | none => ok none
  | some unit =>
    let (resolved, lowerPrepared) ← lower.header s.lower unit.requested
    match resolved with
    | .Later => ok none
    | .Never _ => ok none
    | .Now outer =>
      if room.length = unit.len.val ∧ outer.len.val ≤ assembled.length then
        let (upperWritten, payload) ← upper.emit upperPrepared tick room
        if assembled.val.drop outer.len.val = payload.val then
          let (lowerWritten, frame) ← lower.wrap lowerPrepared tick unit.requested assembled
          ok (some (⟨lowerWritten, upperWritten, .Nothing⟩, pad outer.least.val frame.val))
        else ok none
      else ok none

/-- The native component equations identify the scheduled send and its
wire bytes. -/
theorem scheduledUpperSend.of_parts
    {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N}
    {s : layer.Chain L U Rq' Rq N} {tick : U64}
    {upperPrepared upperWritten : U} {lowerPrepared lowerWritten : L}
    {unit : layer.Header Rq} {outer : layer.Header Rd}
    {room payload assembled frame : Slice U8}
    (prepared : upper.prepare s.upper tick = ok (some unit, upperPrepared))
    (header : lower.header s.lower unit.requested = ok (.Now outer, lowerPrepared))
    (roomLen : room.length = unit.len.val)
    (headerFits : outer.len.val ≤ assembled.length)
    (emitted : upper.emit upperPrepared tick room = ok (upperWritten, payload))
    (payloadMatches : assembled.val.drop outer.len.val = payload.val)
    (wrapped : lower.wrap lowerPrepared tick unit.requested assembled = ok (lowerWritten, frame)) :
    scheduledUpperSend lower upper s tick room assembled =
      ok (some (⟨lowerWritten, upperWritten, .Nothing⟩, pad outer.least.val frame.val)) := by
  simp [scheduledUpperSend, prepared, header, roomLen, headerFits, emitted, payloadMatches, wrapped]

/-- Read a scheduled send from the existing upper-slot emitter.
The room and assembled packet are the actual slices used before padding. -/
theorem scheduledUpperSend.of_emit_through
    {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N}
    {s : layer.Chain L U Rq' Rq N} {tick : U64}
    {upperPrepared upperWritten : U} {lowerPrepared lowerWritten : L}
    {unit : layer.Header Rq} {outer : layer.Header Rd} {total : Usize}
    {input frame : Slice U8}
    (prepared : upper.prepare s.upper tick = ok (some unit, upperPrepared))
    (header : lower.header s.lower unit.requested = ok (.Now outer, lowerPrepared))
    (totalLen : total.val = outer.len.val + unit.len.val)
    (inputLen : input.length = max total.val outer.least.val)
    (emitLength : ∀ {room payload state}, room.length = unit.len.val →
      upper.emit upperPrepared tick room = ok (state, payload) →
      payload.length = room.length)
    (wrapLength : ∀ {assembled wrapped state},
      assembled.length = total.val →
      lower.wrap lowerPrepared tick unit.requested assembled = ok (state, wrapped) →
      wrapped.length = assembled.length)
    (emitted : layer.emit_through lower upper lowerPrepared upperPrepared
      (.Upper outer.len unit.requested total) tick input = ok (lowerWritten, upperWritten, .Nothing, frame)) :
    ∃ room assembled, scheduledUpperSend lower upper s tick room assembled =
      ok (some (⟨lowerWritten, upperWritten, .Nothing⟩, frame.val)) := by
  obtain ⟨room, payload, assembled, wrapped, roomIs, sent, payloadLen, assembledIs, wrote, whole, frameIs⟩ :=
    emit_through_upper_ran (by omega) (by omega)
      (fun roomLen => emitLength (by rw [roomLen]; omega)) wrapLength emitted
  have total_ : total.val ≤ input.val.length := by
    change total.val ≤ input.length; omega
  have roomLen : room.length = unit.len.val := by
    simp only [Slice.length, roomIs, List.slice_length]; omega
  have headLen : (input.val.take outer.len.val).length = outer.len.val := by
    rw [List.length_take]; omega
  have assembledLen : assembled.length = total.val := by
    have : payload.val.length = unit.len.val := payloadLen.trans roomLen
    simp only [Slice.length, assembledIs, List.length_append, headLen]; omega
  have frameBytes : pad outer.least.val wrapped.val = frame.val := by
    have whole' : wrapped.val.length = total.val := whole
    rw [frameIs, pad, whole']
    congr 2; omega
  exact ⟨room, assembled, (scheduledUpperSend.of_parts prepared header roomLen (by omega) sent
    (by rw [assembledIs, List.drop_left' headLen]) wrote).trans (by rw [frameBytes])⟩

/-- A live upper offer and a live lower header determine the lengths
of their writes at this tick. -/
theorem scheduledUpperSend.write_lengths
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedUp : Rq' → Nat → Prop} {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {insideLower : L → U64 → Prop} {insideUpper : U → U64 → Prop}
    {arrivalLower : Bl → Prop} {arrivalUpper : Ab → Prop}
    {fillsLo : Option (Rq → Nat)} (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower (fills := fillsLo))
    {fillsUp : Option (Rq' → Nat)} (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper (fills := fillsUp))
    {s : layer.Chain L U Rq' Rq N} {tick : U64}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    {upperPrepared : U} {lowerPrepared : L}
    {unit : layer.Header Rq} {outer : layer.Header Rd} {total : Usize}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv s history)
    (prepared : up.LayerInst.prepare s.upper tick = ok (some unit, upperPrepared))
    (header : lo.LayerInst.header s.lower unit.requested = ok (.Now outer, lowerPrepared))
    (totalLen : total.val = outer.len.val + unit.len.val) :
    (∀ {room payload state}, room.length = unit.len.val →
      up.LayerInst.emit upperPrepared tick room = ok (state, payload) →
      payload.length = room.length) ∧
    (∀ {assembled wrapped state}, assembled.length = total.val →
      lo.LayerInst.wrap lowerPrepared tick unit.requested assembled = ok (state, wrapped) →
      wrapped.length = assembled.length) := by
  obtain ⟨_, _, lowerLive, upperLive, _⟩ := inv
  obtain ⟨_, _, _, ranPrepare, _, _, output⟩ := upperLaws.prepare tick timeOk upperLive
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranPrepare.symm.trans prepared)
  obtain ⟨_, sized, canEmit, _⟩ := output unit rfl
  obtain ⟨_, _, ranHeader, _, _, output, _⟩ := lowerLaws.header unit.requested lowerLive
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ranHeader.symm.trans header)
  obtain ⟨_, _, canWrap, _⟩ := output outer rfl
  constructor
  · intro room payload state roomLen emitted
    obtain ⟨_, _, ranEmit, payloadLen, _⟩ := canEmit room roomLen
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (ranEmit.symm.trans emitted)
    exact payloadLen.trans roomLen.symm
  · intro assembled wrapped state assembledLen wrote
    have payloadLen : assembled.length - outer.len.val = unit.len.val := by omega
    obtain ⟨_, _, ranWrap, wrappedLen, _⟩ :=
      canWrap tick timeOk assembled (by omega) (payloadLen.symm ▸ sized)
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (ranWrap.symm.trans wrote)
    exact wrappedLen

/-- An admitted scheduled send yields the same history as the actual
upper emission and lower wrap that produced the supplied bytes. -/
theorem scheduledUpperSend.keeps_history
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedUp : Rq' → Nat → Prop} {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {insideLower : L → U64 → Prop} {insideUpper : U → U64 → Prop}
    {arrivalLower : Bl → Prop} {arrivalUpper : Ab → Prop}
    {fillsLo : Option (Rq → Nat)} (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower (fills := fillsLo))
    {fillsUp : Option (Rq' → Nat)} (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper (fills := fillsUp))
    {s after : layer.Chain L U Rq' Rq N} {tick : U64}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    {room assembled : Slice U8} {bytes : List U8}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv s history)
    (send : scheduledUpperSend lo.LayerInst up.LayerInst s tick room assembled = ok (some (after, bytes))) :
    ∃ beforeSend device, GrownOnly (insideUpper s.upper tick) (callTime tick) history beforeSend ∧
      ChainInv lo up lowerInv upperInv after (beforeSend ++ [.down (.unit device bytes)]) := by
  unfold scheduledUpperSend at send
  obtain ⟨⟨offer, upperPrepared⟩, prepared, send⟩ := Library.bind_ok_inv send
  simp only [uncurry_apply_pair] at send
  cases offer with
  | none => cases Library.ok_inj send
  | some unit =>
    obtain ⟨⟨resolved, lowerPrepared⟩, header, send⟩ := Library.bind_ok_inv send
    simp only [uncurry_apply_pair] at send
    cases resolved with
    | Later | Never => cases Library.ok_inj send
    | Now outer =>
      dsimp only at send
      by_cases fits : room.length = unit.len.val ∧ outer.len.val ≤ assembled.length
      · rw [ite_eq_left fits] at send
        obtain ⟨⟨upperWritten, payload⟩, emitted, send⟩ := Library.bind_ok_inv send
        simp only [uncurry_apply_pair] at send
        by_cases payloadMatches : assembled.val.drop outer.len.val = payload.val
        · rw [ite_eq_left payloadMatches] at send
          obtain ⟨⟨lowerWritten, frame⟩, wrapped, send⟩ := Library.bind_ok_inv send
          simp only [uncurry_apply_pair] at send
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Library.ok_inj send))
          obtain ⟨prior, grew, kept⟩ := chain_scheduled_upper_emit lowerLaws upperLaws
            timeOk inv prepared fits.1 emitted header fits.2 payloadMatches wrapped
          exact ⟨prior, outer.requested, grew, kept⟩
        · rw [ite_eq_right payloadMatches] at send
          cases Library.ok_inj send
      · rw [ite_eq_right fits] at send
        cases Library.ok_inj send

end Machines.Calls
