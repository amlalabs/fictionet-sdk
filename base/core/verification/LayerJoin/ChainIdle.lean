module
public import LayerJoin.Reach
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
    (lawful : Lawful lo api bound back backMid lowerInv sizedMid sizedDown okT inside arrivalOk)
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
    (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower)
    (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper)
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
  obtain ⟨room, putPayload, ranged, rangeValue, payloadWrite⟩ :=
    index_range_mut input outer.len total ⟨by omega, by omega⟩
  have roomLen : room.length = unit.len.val := by
    simp only [Slice.length, rangeValue, List.slice_length]
    change input.val.length = max total.val outer.least.val at inputLen
    omega
  unfold layer.emit_through at emitted
  dsimp only at emitted
  change core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) input
    { start := outer.len, «end» := total } = ok (room, putPayload) at ranged
  rw [ranged, bind_ok, uncurry_apply_pair] at emitted
  obtain ⟨⟨upperOut, payload⟩, sent, emitted⟩ := Library.bind_ok_inv emitted
  simp only [uncurry_apply_pair] at emitted
  have payloadLen := (emitLength roomLen sent).trans roomLen
  have writtenLen : (putPayload payload).length = input.length := by
    change (putPayload payload).val.length = input.val.length
    rw [payloadWrite, List.length_setSlice!]
  obtain ⟨assembled, putFrame, sliced, prefixValue, frameWrite⟩ :=
    index_to_mut (putPayload payload) total (by rw [writtenLen, inputLen]; exact le_max_left _ _)
  have preLen : (input.val.take outer.len.val).length = outer.len.val := by
    simp only [List.length_take]
    change input.val.length = max total.val outer.least.val at inputLen
    omega
  have prefixPayloadLen : (input.val.take outer.len.val ++ payload.val).length = total.val := by
    simp only [List.length_append, preLen]
    change payload.val.length = unit.len.val at payloadLen
    omega
  have payloadWritten : (putPayload payload).val =
      (input.val.take outer.len.val ++ payload.val) ++ input.val.drop total.val := by
    rw [payloadWrite, setSlice_eq (by
      change outer.len.val + payload.length ≤ input.length
      omega)]
    change payload.val.length = unit.len.val at payloadLen
    rw [payloadLen, ← totalLen]
  have prefixPayload : assembled.val = input.val.take outer.len.val ++ payload.val := by
    rw [prefixValue, List.slice_zero_j, payloadWritten, List.take_left' prefixPayloadLen]
  have assembledLen : assembled.length = total.val := by
    change assembled.val.length = total.val
    rw [prefixPayload]
    exact prefixPayloadLen
  have payloadMatches : assembled.val.drop outer.len.val = payload.val := by
    rw [prefixPayload, List.drop_left' preLen]
  change core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
    (putPayload payload) { «end» := total } = ok (assembled, putFrame) at sliced
  rw [sliced, bind_ok, uncurry_apply_pair] at emitted
  obtain ⟨⟨lowerOut, wrapped⟩, wrote, emitted⟩ := Library.bind_ok_inv emitted
  simp only [uncurry_apply_pair] at emitted
  have wrappedLen := (wrapLength assembledLen wrote).trans assembledLen
  have afterLen : (putFrame wrapped).length = input.length := by
    change (putFrame wrapped).val.length = input.length
    rw [frameWrite, List.length_setSlice!]
    exact writtenLen
  have whole : (putFrame wrapped).val = wrapped.val ++ (putPayload payload).val.drop total.val := by
    rw [frameWrite, setSlice_eq (by change 0 + wrapped.length ≤ (putPayload payload).length; omega)]
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    change wrapped.val.length = total.val at wrappedLen
    rw [wrappedLen]
  obtain ⟨out, resultEq, wireBytes⟩ :
      ∃ out : Slice U8,
        (lowerOut, upperOut, layer.Pending.Nothing, out) =
          (lowerWritten, upperWritten, layer.Pending.Nothing, frame) ∧
        out.val = pad outer.least.val wrapped.val := by
    by_cases short : total < (putFrame wrapped).len
    · rw [ite_eq_left short] at emitted
      obtain ⟨back, ranged, fillBack⟩ := index_from (putFrame wrapped) total (by
        rw [afterLen, inputLen]; exact le_max_left _ _)
      obtain ⟨zeros, filled, zerosValue⟩ := fill_zero ((putFrame wrapped).drop total)
      change core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        (putFrame wrapped) { start := total } = ok ((putFrame wrapped).drop total, back) at ranged
      rw [ranged, bind_ok, uncurry_apply_pair, filled, bind_ok] at emitted
      have shortage : total.val < (putFrame wrapped).length := short
      have frameSize : input.length = outer.least.val := by omega
      have zerosLen : zeros.val.length = outer.least.val - total.val := by
        rw [zerosValue]
        simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop, List.length_replicate]
        change (putFrame wrapped).val.length = input.length at afterLen
        rw [afterLen, frameSize]
      have frameBytes : (back zeros).val = pad outer.least.val wrapped.val := by
        rw [fillBack, setSlice_eq (by
          change total.val + zeros.val.length ≤ (putFrame wrapped).length
          omega), whole]
        change wrapped.val.length = total.val at wrappedLen
        rw [List.take_left' wrappedLen]
        have noTail : (wrapped.val ++ List.drop total.val (putPayload payload).val).length ≤
            total.val + zeros.val.length := by
          simp only [List.length_append, List.length_drop, wrappedLen, zerosLen]
          change (putPayload payload).val.length = input.length at writtenLen
          omega
        rw [List.drop_eq_nil_of_le noTail, List.append_nil, zerosValue]
        simp only [pad, wrappedLen, Slice.length, Slice.getElem!_val_drop, List.length_drop]
        change (putFrame wrapped).val.length = input.length at afterLen
        rw [afterLen, frameSize]
      exact ⟨back zeros, Library.ok_inj emitted, frameBytes⟩
    · rw [ite_eq_right short] at emitted
      have notShort : ¬ total.val < (putFrame wrapped).length := short
      have least : outer.least.val ≤ wrapped.length := by omega
      have noTail : (putPayload payload).val.length ≤ total.val := by
        change (putPayload payload).length ≤ total.val
        omega
      exact ⟨putFrame wrapped, Library.ok_inj emitted, by
        rw [whole, List.drop_eq_nil_of_le noTail, List.append_nil, pad_of_le least]⟩
  have loEq := congrArg Prod.fst resultEq
  have upEq := congrArg (fun result => result.2.1) resultEq
  have wireEq := congrArg (fun result => result.2.2.2) resultEq
  dsimp only at loEq upEq wireEq
  have exactBytes : pad outer.least.val wrapped.val = frame.val := by
    rw [← wireBytes, wireEq]
  refine ⟨room, assembled, ?_⟩
  exact (scheduledUpperSend.of_parts prepared header roomLen
    (by omega) sent payloadMatches wrote).trans (by rw [loEq, upEq, exactBytes])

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
    (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower)
    (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper)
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
    (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower)
    (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper)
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

/-- Prepare an upper reservation at this tick and compute its grant length.
The lower layer only resolves the selected request's header. -/
def scheduledUpperReserve
    (lower : layer.Layer L Rq Rd N) (upper : layer.Layer U Rq' Rq N)
    (s : layer.Chain L U Rq' Rq N) (tick : U64) :
    Result (Option (layer.Chain L U Rq' Rq N × Usize)) := do
  let (offer, upperPrepared) ← upper.prepare s.upper tick
  match offer with
  | none => ok none
  | some unit =>
    let (resolved, lowerPrepared) ← lower.header s.lower unit.requested
    match resolved with
    | .Now outer =>
      let total ← outer.len + unit.len
      let grant := if total < outer.least then outer.least else total
      ok (some (⟨lowerPrepared, upperPrepared, .Upper outer.len unit.requested total⟩, grant))
    | .Later => ok none
    | .Never _ => ok none

theorem scheduledUpperReserve.of_parts
    {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N}
    {s : layer.Chain L U Rq' Rq N} {tick : U64}
    {upperPrepared : U} {lowerPrepared : L} {total : Usize}
    {unit : layer.Header Rq} {outer : layer.Header Rd}
    (prepared : upper.prepare s.upper tick = ok (some unit, upperPrepared))
    (header : lower.header s.lower unit.requested = ok (.Now outer, lowerPrepared))
    (added : outer.len + unit.len = ok total) :
    scheduledUpperReserve lower upper s tick =
      ok (some (⟨lowerPrepared, upperPrepared, .Upper outer.len unit.requested total⟩,
        if total < outer.least then outer.least else total)) := by
  simp [scheduledUpperReserve, prepared, header, added]

/-- Reservation keeps the prepared component states without logging a
send. Any history growth belongs to the actual upper prepare. -/
theorem scheduledUpperReserve.keeps_history
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedUp : Rq' → Nat → Prop} {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {insideLower : L → U64 → Prop} {insideUpper : U → U64 → Prop}
    {arrivalLower : Bl → Prop} {arrivalUpper : Ab → Prop}
    (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower)
    (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper)
    {s after : layer.Chain L U Rq' Rq N} {tick : U64} {grant : Usize}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv s history)
    (reserve : scheduledUpperReserve lo.LayerInst up.LayerInst s tick = ok (some (after, grant))) :
    ∃ nextHistory, GrownOnly (insideUpper s.upper tick) (callTime tick) history nextHistory ∧
      ChainInv lo up lowerInv upperInv after nextHistory := by
  obtain ⟨lowerHistory, upperHistory, lowerLive, upperLive, linked, below, came,
    down, out, above, lost, deferrals⟩ := inv
  obtain ⟨offer, upper, _, prepared, grewUpper, keptUpper, _⟩ :=
    upperLaws.prepare tick timeOk upperLive
  unfold scheduledUpperReserve at reserve
  rw [prepared, bind_ok, uncurry_apply_pair] at reserve
  cases offer with
  | none => cases Library.ok_inj reserve
  | some unit =>
    obtain ⟨resolved, lower, header, keptLower, _⟩ := lowerLaws.header unit.requested lowerLive
    dsimp only at reserve
    rw [header, bind_ok, uncurry_apply_pair] at reserve
    cases resolved with
    | Later | Never _ => cases Library.ok_inj reserve
    | Now _ =>
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (Library.ok_inj reserve))
      obtain ⟨next, grew, linked, below, came, down, out, above, lost, deferrals⟩ :=
        chain_grown (GrownOnly.refl (P := False) (now := callTime tick) lowerHistory) grewUpper
          linked below came down out above lost deferrals
      exact ⟨next, grew.mono (fun why => why.resolve_left id),
        _, _, keptLower, keptUpper, linked, below, came, down, out, above, lost, deferrals⟩

/-- Settle a refused or deferred upper offer before the next lower call. -/
def scheduledUpperRetry
    (lower : layer.Layer L Rq Rd N) (upper : layer.Layer U Rq' Rq N)
    (s : layer.Chain L U Rq' Rq N) (tick : U64) :
    Result (Option (layer.Chain L U Rq' Rq N)) := do
  let (offer, upperPrepared) ← upper.prepare s.upper tick
  match offer with
  | none => ok none
  | some unit =>
    let (resolved, lowerPrepared) ← lower.header s.lower unit.requested
    match resolved with
    | .Now _ => ok none
    | .Never why =>
      let written ← upper.unsent upperPrepared tick why
      ok (some ⟨lowerPrepared, written, .Nothing⟩)
    | .Later =>
      let wanted ← lower.want lowerPrepared tick unit.requested
      let (token, lowerWritten) ← lower.resolving_v6 wanted unit.requested
      let waiting ← match token with
        | none => ok upperPrepared
        | some t => upper.waiting_for_v6 upperPrepared t
      let written ← upper.deferred waiting tick
      ok (some ⟨lowerWritten, written, .Nothing⟩)

theorem scheduledUpperRetry.of_refusal
    {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N}
    {s : layer.Chain L U Rq' Rq N} {tick : U64}
    {upperPrepared upperWritten : U} {lowerPrepared : L}
    {unit : layer.Header Rq} {why : N}
    (prepared : upper.prepare s.upper tick = ok (some unit, upperPrepared))
    (header : lower.header s.lower unit.requested = ok (.Never why, lowerPrepared))
    (unsent : upper.unsent upperPrepared tick why = ok upperWritten) :
    scheduledUpperRetry lower upper s tick = ok (some ⟨lowerPrepared, upperWritten, .Nothing⟩) := by
  simp [scheduledUpperRetry, prepared, header, unsent]

theorem scheduledUpperRetry.of_deferral
    {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N}
    {s : layer.Chain L U Rq' Rq N} {tick : U64}
    {upperPrepared waiting upperWritten : U} {lowerPrepared wanted lowerWritten : L}
    {unit : layer.Header Rq} {token : Option U64}
    (prepared : upper.prepare s.upper tick = ok (some unit, upperPrepared))
    (header : lower.header s.lower unit.requested = ok (.Later, lowerPrepared))
    (want : lower.want lowerPrepared tick unit.requested = ok wanted)
    (resolving : lower.resolving_v6 wanted unit.requested = ok (token, lowerWritten))
    (wait : (match (generalizing := false) token with
      | none => ok upperPrepared
      | some t => upper.waiting_for_v6 upperPrepared t) = ok waiting)
    (deferred : upper.deferred waiting tick = ok upperWritten) :
    scheduledUpperRetry lower upper s tick = ok (some ⟨lowerWritten, upperWritten, .Nothing⟩) := by
  simp [scheduledUpperRetry, prepared, header, want, resolving, wait, deferred]

theorem scheduledUpperRetry.keeps_history
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedUp : Rq' → Nat → Prop} {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {insideLower : L → U64 → Prop} {insideUpper : U → U64 → Prop}
    {arrivalLower : Bl → Prop} {arrivalUpper : Ab → Prop}
    (lowerLaws : Lawful lo api₁ b₁ back backMid lowerInv sizedMid sizedDown okT insideLower arrivalLower)
    (upperLaws : Lawful up api₂ b₂ backMid backUp upperInv sizedUp sizedMid okT insideUpper arrivalUpper)
    (res : JoinResolution lo up lowerInv upperInv okT)
    {s after : layer.Chain L U Rq' Rq N} {tick : U64}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv s history)
    (retry : scheduledUpperRetry lo.LayerInst up.LayerInst s tick = ok (some after)) :
    ∃ nextHistory, ChainInv lo up lowerInv upperInv after nextHistory := by
  obtain ⟨lowerHistory, upperHistory, lowerLive, upperLive, linked, below, came,
    down, out, above, lost, deferrals⟩ := inv
  obtain ⟨offer, upper, preparedHistory, prepared, grewUpper, keptUpper, outputs⟩ :=
    upperLaws.prepare tick timeOk upperLive
  cases offer with
  | none => simp [scheduledUpperRetry, prepared] at retry
  | some unit =>
    obtain ⟨_, _, _, refuseUpper, deferUpper⟩ := outputs unit rfl
    obtain ⟨resolved, lower, header, keptLower, _, _, refuseLower⟩ :=
      lowerLaws.header unit.requested lowerLive
    obtain ⟨next, _, linked, below, came, down, out, above, lost, deferrals⟩ :=
      chain_grown (GrownOnly.refl (P := False) (now := callTime tick) lowerHistory) grewUpper
        linked below came down out above lost deferrals
    cases resolved with
    | Now _ => simp [scheduledUpperRetry, prepared, header] at retry
    | Never why =>
      obtain ⟨written, unsent, keptUpper⟩ := refuseUpper why
      have eq := Option.some.inj (Library.ok_inj
        ((of_refusal prepared header unsent).symm.trans retry))
      subst after
      exact ⟨next, _, _, refuseLower why rfl tick timeOk, keptUpper,
        ⟨by simp [linked.up], by simp [Item.asked, linked.down], by simp [linked.failed],
          by simp [linked.waiting]⟩, by simp [below], by simp [came], by simp [down],
        by simp [out], by simp [above], lost, by simp [deferrals.lower], by simp [deferrals.upper],
        by simp [deferrals.resolving], by simp [deferrals.failed]⟩
    | Later =>
      obtain ⟨wanted, want, keptWanted⟩ := lowerLaws.want tick timeOk unit.requested keptLower
      obtain ⟨token, lowerWritten, resolving, keptResolved⟩ := res.resolving unit.requested keptWanted
      obtain ⟨defaultWritten, defaultDeferred, defaultKept⟩ := deferUpper
      obtain ⟨waiting, written, wait, deferred, keptDeferred⟩ : ∃ waiting written,
          (match token with
            | none => ok upper
            | some t => up.LayerInst.waiting_for_v6 upper t) = ok waiting ∧
          up.LayerInst.deferred waiting tick = ok written ∧
          upperInv written ((preparedHistory ++ token.toList.map fun t => Ev.waiting t.val) ++
            [Ev.deferred (callTime tick)]) := by
        cases token with
        | none => exact ⟨upper, defaultWritten, rfl, defaultDeferred, by simpa using defaultKept⟩
        | some t =>
          obtain ⟨waiting, written, wait, deferred, kept⟩ :=
            res.waiting t keptWanted resolving defaultDeferred defaultKept upperLive prepared keptUpper
          exact ⟨waiting, written, wait, deferred, by simpa using kept⟩
      have eq := Option.some.inj (Library.ok_inj
        ((of_deferral prepared header want resolving wait deferred).symm.trans retry))
      subst after
      obtain ⟨linked, below, came, down, out, above, lost, deferrals⟩ :=
        chain_resolution_step token linked below came down out above lost deferrals
      obtain ⟨next, _, linked, below, came, down, out, above, lost, deferrals⟩ :=
        chain_grown (GrownOnly.refl (P := False) (now := callTime tick) _)
          (GrownOnly.one (P := True) trivial _) linked below came down out above lost deferrals
      exact ⟨next, _, _, keptResolved, keptDeferred, linked, below, came, down, out, above, lost, deferrals⟩

/-- Scheduler operations performed separately from the ordinary chain calls. -/
inductive ChainScheduleCall where
  | prepare (tick : U64)
  | sendUpper (tick : U64) (room assembled : Slice U8)
  | reserveUpper (tick : U64)
  | retryUpper (tick : U64)
  | pull (tick : U64)
  | failedPull (tick : U64)
  | unblock

/-- Replay the recorded scheduler operations at their actual clocks. The
resolution failure and the following unblocking can enclose report reads. -/
def chainScheduleApi
    (lower : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (upper : layer.Layer U Rq' Rq N)
    (api : Api (layer.Chain L U Rq' Rq N) Q A) :
    Api (layer.Chain L U Rq' Rq N) (Sum Q ChainScheduleCall) (Sum A Bool) where
  admits state request := match request with
    | .inl q => api.admits state q
    | .inr (.prepare tick) => ∃ s, lower.LayerInst.prepare state.lower tick = ok (none, s)
    | .inr (.sendUpper tick room assembled) => ∃ after bytes,
      scheduledUpperSend lower.LayerInst upper state tick room assembled = ok (some (after, bytes))
    | .inr (.reserveUpper tick) => ∃ after grant,
      scheduledUpperReserve lower.LayerInst upper state tick = ok (some (after, grant))
    | .inr (.retryUpper tick) => ∃ after,
      scheduledUpperRetry lower.LayerInst upper state tick = ok (some after)
    | .inr (.pull tick) => ∃ s, lower.pull state.lower tick = ok (.Nothing, s)
    | .inr (.failedPull tick) => ∃ middle hop next,
      lower.pull state.lower tick = ok (.Taken, middle) ∧
      lower.LayerInst.take_failed_v6 middle = ok (some hop, next)
    | .inr .unblock => True
  call state now request := match request with
    | .inl q => do
      let (answer, next) ← api.call state now q
      ok (.inl answer, next)
    | .inr (.prepare tick) =>
      if tick = now then do
        let (offer, prepared) ← lower.LayerInst.prepare state.lower tick
        match offer with
        | none => ok (.inr true, { state with lower := prepared })
        | some _ => ok (.inr false, state)
      else ok (.inr false, state)
    | .inr (.sendUpper tick room assembled) =>
      if tick = now then do
        let sent ← scheduledUpperSend lower.LayerInst upper state tick room assembled
        match sent with
        | some (after, _) => ok (.inr true, after)
        | none => ok (.inr false, state)
      else ok (.inr false, state)
    | .inr (.reserveUpper tick) =>
      if tick = now then do
        let reservation ← scheduledUpperReserve lower.LayerInst upper state tick
        match reservation with
        | some (after, _) => ok (.inr true, after)
        | none => ok (.inr false, state)
      else ok (.inr false, state)
    | .inr (.retryUpper tick) =>
      if tick = now then do
        let retry ← scheduledUpperRetry lower.LayerInst upper state tick
        match retry with
        | some after => ok (.inr true, after)
        | none => ok (.inr false, state)
      else ok (.inr false, state)
    | .inr (.pull tick) =>
      if tick = now then do
        let (report, written) ← lower.pull state.lower tick
        match report with
        | .Nothing => ok (.inr true, { state with lower := written })
        | .Up _ => ok (.inr false, state)
        | .Taken => ok (.inr false, state)
      else ok (.inr false, state)
    | .inr (.failedPull tick) =>
      if tick = now then do
        let (report, middle) ← lower.pull state.lower tick
        match report with
        | .Taken =>
          let (notice, next) ← lower.LayerInst.take_failed_v6 middle
          match notice with
          | some hop =>
            let notified ← upper.failed_v6 state.upper tick hop
            ok (.inr true, { state with lower := next, upper := notified })
          | none => ok (.inr false, state)
        | .Nothing => ok (.inr false, state)
        | .Up _ => ok (.inr false, state)
      else ok (.inr false, state)
    | .inr .unblock => do
      let next ← upper.unblocked state.upper
      ok (.inr true, { state with upper := next })

theorem chainScheduleApi.call_idle {K : Type}
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N K}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state : layer.Chain L U Rq' Rq N} {lower : L} {tick : U64}
    (idle : lo.LayerInst.prepare state.lower tick = ok (none, lower)) :
    (chainScheduleApi lo up api).call state tick (.inr (.prepare tick)) =
      ok (.inr true, { state with lower }) := by
  simp [chainScheduleApi, idle]

theorem chainScheduleApi.call_send_upper
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state after : layer.Chain L U Rq' Rq N} {tick : U64}
    {room assembled : Slice U8} {bytes : List U8}
    (send : scheduledUpperSend lo.LayerInst up state tick room assembled = ok (some (after, bytes))) :
    (chainScheduleApi lo up api).call state tick (.inr (.sendUpper tick room assembled)) =
      ok (.inr true, after) := by
  simp [chainScheduleApi, send]

theorem chainScheduleApi.call_reserve_upper
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state after : layer.Chain L U Rq' Rq N} {tick : U64} {grant : Usize}
    (reserve : scheduledUpperReserve lo.LayerInst up state tick = ok (some (after, grant))) :
    (chainScheduleApi lo up api).call state tick (.inr (.reserveUpper tick)) =
      ok (.inr true, after) := by
  simp [chainScheduleApi, reserve]

theorem chainScheduleApi.call_retry_upper
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state after : layer.Chain L U Rq' Rq N} {tick : U64}
    (retry : scheduledUpperRetry lo.LayerInst up state tick = ok (some after)) :
    (chainScheduleApi lo up api).call state tick (.inr (.retryUpper tick)) =
      ok (.inr true, after) := by
  simp [chainScheduleApi, retry]

theorem chainScheduleApi.call_idle_pull {K : Type}
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N K}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state : layer.Chain L U Rq' Rq N} {lower : L} {tick : U64}
    (idle : lo.pull state.lower tick = ok (.Nothing, lower)) :
    (chainScheduleApi lo up api).call state tick (.inr (.pull tick)) =
      ok (.inr true, { state with lower }) := by
  simp [chainScheduleApi, idle]

theorem chainScheduleApi.call_failed_pull
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state : layer.Chain L U Rq' Rq N}
    {middle lower : L} {upper : U} {tick hop : U64}
    (pull : lo.pull state.lower tick = ok (.Taken, middle))
    (read : lo.LayerInst.take_failed_v6 middle = ok (some hop, lower))
    (failed : up.failed_v6 state.upper tick hop = ok upper) :
    (chainScheduleApi lo up api).call state tick (.inr (.failedPull tick)) =
      ok (.inr true, { state with lower, upper }) := by
  simp [chainScheduleApi, pull, read, failed]

theorem chainScheduleApi.call_unblock
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q A}
    {state : layer.Chain L U Rq' Rq N} {upper : U} {tick : U64}
    (unblock : up.unblocked state.upper = ok upper) :
    (chainScheduleApi lo up api).call state tick (.inr .unblock) =
      ok (.inr true, { state with upper }) := by
  simp [chainScheduleApi, unblock]

private theorem chain_lower_pull_none
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api : Api L Q A} {bound : Nat} {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT : U64 → Prop} {inside : L → U64 → Prop} {arrivalOk : Bl → Prop}
    (lawful : Lawful lo api bound back backMid lowerInv sizedMid sizedDown okT inside arrivalOk)
    {state : layer.Chain L U Rq' Rq N} {tick : U64} {lower : L}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (timeOk : okT tick)
    (inv : ChainInv lo up lowerInv upperInv state history)
    (idle : lo.pull state.lower tick = ok (.Nothing, lower)) :
    ChainInv lo up lowerInv upperInv { state with lower } history := by
  obtain ⟨h1, h2, related, frame⟩ := inv
  obtain ⟨report, written, pull, kept⟩ := lawful.pull tick timeOk related
  rw [idle] at pull
  simp only [ok.injEq, Prod.mk.injEq] at pull
  obtain ⟨rfl, rfl⟩ := pull
  exact ⟨h1, h2, by simpa only [pulled, List.append_nil] using kept, frame⟩

private theorem chain_failed_pull
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {api : Api L Q A} {bound : Nat} {back : Rf → Bl → Prop}
    {backMid : Ur → Ab → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedMid : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {inside : L → U64 → Prop}
    (laws : Lawful lo api bound back backMid lowerInv sizedMid sizedDown (fun _ => True) inside)
    (res : JoinResolution lo up lowerInv upperInv (fun _ => True))
    {state : layer.Chain L U Rq' Rq N} {tick hop : U64} {middle lower : L}
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (inv : ChainInv lo up lowerInv upperInv state history)
    (pull : lo.pull state.lower tick = ok (.Taken, middle))
    (read : lo.LayerInst.take_failed_v6 middle = ok (some hop, lower)) :
    ∃ upper, up.LayerInst.failed_v6 state.upper tick hop = ok upper ∧
      ChainInv lo up lowerInv upperInv { state with lower, upper } history := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨p, s, pulledEq, j₁⟩ := laws.pull tick trivial i₁
  rw [pull] at pulledEq
  simp only [ok.injEq, Prod.mk.injEq] at pulledEq
  obtain ⟨rfl, rfl⟩ := pulledEq
  obtain ⟨notice, l, readEq, il⟩ := res.takeFailed j₁
  rw [read] at readEq
  simp only [ok.injEq, Prod.mk.injEq] at readEq
  obtain ⟨rfl, rfl⟩ := readEq
  obtain ⟨upper, report, iu⟩ := res.failed hop j₁ read trivial i₂
  refine ⟨upper, report, _, _, il, iu,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, lk.up, lk.down, lk.failed,
    lk.waiting, eb, ev, ed, eu, ea, eh]

variable {K : Type}

/-- Existing chains still replay their original traces with the separate
scheduler operations available. -/
theorem Reach.withScheduleCalls
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {chain : layer.Takes (layer.Chain L U Rq' Rq N) Bl Ab' Rf Ur' Rq' Rd N K}
    {up : layer.Layer U Rq' Rq N}
    {api : Api (layer.Chain L U Rq' Rq N) Q' A'} {backUp : Ur' → Ab' → Prop}
    {sized : Rq' → Nat → Prop} {initial final : layer.Chain L U Rq' Rq N}
    (run : Reach chain api backUp initial sized final) :
    Reach chain (chainScheduleApi lo up api) backUp initial sized final := by
  refine run.oneCall (P := Reach chain (chainScheduleApi lo up api) backUp initial sized) .start ?_
  intro before after tick kind reached step
  cases step with
  | arrive e neq => exact .arrive reached e neq
  | refused arrive backs refuse => exact .refused reached arrive backs refuse
  | release arrive release => exact .release reached arrive release
  | heldRefused arrive held backs refuse release =>
    exact .heldRefused reached arrive held backs refuse release
  | @call _ request answer admitted returned =>
    refine .call (now := tick) (q := .inl request) (x := .inl answer) reached admitted ?_
    simp [chainScheduleApi, returned]
  | pull e => exact .pull reached e
  | pulledRefused pull backs refuse => exact .pulledRefused reached pull backs refuse
  | want e => exact .want reached e
  | prepare e => exact .prepare reached e
  | emit prepare len emit => exact .emit reached prepare len emit
  | unsent prepare unsent => exact .unsent reached prepare unsent
  | deferred prepare defer => exact .deferred reached prepare defer
  | wrap header len sized wrap => exact .wrap reached header len sized wrap

/-- Replay scheduler calls with the component history laws. The split
resolution call records the failure before any addressed report reads. -/
theorem chain_schedule_reach
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {chain : layer.Takes (layer.Chain L U Rq' Rq N) Bl Ab' Rf Ur' Rq' Rd N K}
    {baseApi : Api (layer.Chain L U Rq' Rq N) Q' A'}
    {lowerApi : Api L Q A} {lowerBound chainBound : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur → Ab → Prop} {backUp : Ur' → Ab' → Prop}
    {lowerInv : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {upperInv : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {sizedMid : Rq → Nat → Prop} {sizedUp : Rq' → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {lowerInside : L → U64 → Prop}
    {chainInside : layer.Chain L U Rq' Rq N → U64 → Prop}
    (lowerLaws : Lawful lo lowerApi lowerBound back backMid lowerInv sizedMid sizedDown
      (fun _ => True) lowerInside)
    {upperApi : Api U Q' A'} {upperBound : Nat} {upperInside : U → U64 → Prop} {upperArrival : Ab → Prop}
    (upperLaws : Lawful up
      upperApi upperBound backMid backUp upperInv sizedUp sizedMid
      (fun _ => True) upperInside upperArrival)
    (res : JoinResolution lo up lowerInv upperInv (fun _ => True))
    (chainLaws : Lawful chain baseApi chainBound back backUp (ChainInv lo up lowerInv upperInv)
      sizedUp sizedDown (fun _ => True) chainInside)
    (answers : Answers chain backUp (ChainInv lo up lowerInv upperInv))
    {initial final : layer.Chain L U Rq' Rq N}
    (run : Reach chain (chainScheduleApi lo up.LayerInst baseApi) backUp initial sizedUp final)
    {history : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    (start : ChainInv lo up lowerInv upperInv initial history) :
    ∃ nextHistory, ChainInv lo up lowerInv upperInv final nextHistory := by
  refine run.oneCall (P := fun state => ∃ h, ChainInv lo up lowerInv upperInv state h)
    ⟨history, start⟩ ?_
  intro before after now kind witnessed step
  obtain ⟨h, inv⟩ := witnessed
  have keep {k} (ordinary : OneCall chain baseApi backUp sizedUp now before after k) :
      ∃ h', ChainInv lo up lowerInv upperInv after h' :=
    let ⟨h', _, _, kept⟩ := chainLaws.oneCall answers trivial ordinary inv
    ⟨h', kept⟩
  cases step with
  | @call _ request answer admitted returned =>
    cases request with
    | inl q =>
      change baseApi.admits before q at admitted
      change (do
        let (value, state) ← baseApi.call before now q
        ok (Sum.inl value, state)) = ok (answer, after) at returned
      obtain ⟨value, state, called, kept⟩ := chainLaws.call now trivial q admitted inv
      rw [called, bind_ok] at returned
      change ok ((Sum.inl value : Sum A' Bool), state) = ok (answer, after) at returned
      simp only [ok.injEq, Prod.mk.injEq] at returned
      exact ⟨_, returned.2 ▸ kept⟩
    | inr lowerRequest =>
      cases lowerRequest with
      | prepare tick =>
        obtain ⟨lower, idle⟩ := admitted
        by_cases current : tick = now
        · subst tick
          have eq := (chainScheduleApi.call_idle idle).symm.trans returned
          simp only [ok.injEq, Prod.mk.injEq] at eq
          obtain ⟨_, rfl⟩ := eq
          obtain ⟨h', _, kept⟩ := chain_lower_prepare_none lowerLaws trivial inv idle
          exact ⟨h', kept⟩
        · simp [chainScheduleApi, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
      | sendUpper tick room assembled =>
        obtain ⟨written, bytes, send⟩ := admitted
        by_cases current : tick = now
        · subst tick
          have eq := (chainScheduleApi.call_send_upper send).symm.trans returned
          simp only [ok.injEq, Prod.mk.injEq] at eq
          obtain ⟨_, rfl⟩ := eq
          obtain ⟨_, _, _, kept⟩ := scheduledUpperSend.keeps_history lowerLaws upperLaws trivial inv send
          exact ⟨_, kept⟩
        · simp [chainScheduleApi, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
      | reserveUpper tick =>
        obtain ⟨written, grant, reserve⟩ := admitted
        by_cases current : tick = now
        · subst tick
          have eq := (chainScheduleApi.call_reserve_upper reserve).symm.trans returned
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj eq
          obtain ⟨_, _, kept⟩ := scheduledUpperReserve.keeps_history lowerLaws upperLaws trivial inv reserve
          exact ⟨_, kept⟩
        · simp [chainScheduleApi, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
      | retryUpper tick =>
        obtain ⟨written, retry⟩ := admitted
        by_cases current : tick = now
        · subst tick
          have eq := (chainScheduleApi.call_retry_upper retry).symm.trans returned
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj eq
          exact scheduledUpperRetry.keeps_history lowerLaws upperLaws res trivial inv retry
        · simp [chainScheduleApi, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
      | pull tick =>
        obtain ⟨lower, idle⟩ := admitted
        by_cases current : tick = now
        · subst tick
          have eq := (chainScheduleApi.call_idle_pull idle).symm.trans returned
          simp only [ok.injEq, Prod.mk.injEq] at eq
          obtain ⟨_, rfl⟩ := eq
          exact ⟨h, chain_lower_pull_none lowerLaws trivial inv idle⟩
        · simp [chainScheduleApi, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
      | failedPull tick =>
        obtain ⟨pulled, hop, lower, pull, read⟩ := admitted
        by_cases current : tick = now
        · subst tick
          obtain ⟨upper, failed, kept⟩ := chain_failed_pull lowerLaws res inv pull read
          have eq := (chainScheduleApi.call_failed_pull pull read failed).symm.trans returned
          simp only [ok.injEq, Prod.mk.injEq] at eq
          exact ⟨h, eq.2 ▸ kept⟩
        · simp [chainScheduleApi, current] at returned
          obtain ⟨_, rfl⟩ := returned
          exact ⟨h, inv⟩
      | unblock =>
        obtain ⟨h₁, h₂, loInv, upInv, frame⟩ := inv
        obtain ⟨upper, unblocked, kept⟩ := upperLaws.unblocked upInv
        have eq := (chainScheduleApi.call_unblock unblocked).symm.trans returned
        simp only [ok.injEq, Prod.mk.injEq] at eq
        exact ⟨h, eq.2 ▸ ⟨h₁, h₂, loInv, kept, frame⟩⟩
  | arrive e neq => exact keep (.arrive e neq)
  | refused arrive backs refuse => exact keep (.refused arrive backs refuse)
  | release arrive release => exact keep (.release arrive release)
  | heldRefused arrive held backs refuse release =>
    exact keep (.heldRefused arrive held backs refuse release)
  | pull e => exact keep (.pull e)
  | pulledRefused pull backs refuse => exact keep (.pulledRefused pull backs refuse)
  | want e => exact keep (.want e)
  | prepare e => exact keep (.prepare e)
  | emit prepare len emit => exact keep (.emit prepare len emit)
  | unsent prepare unsent => exact keep (.unsent prepare unsent)
  | deferred prepare defer => exact keep (.deferred prepare defer)
  | wrap header len sized wrap => exact keep (.wrap header len sized wrap)

#print axioms chain_lower_prepare_none
#print axioms chain_upper_writeback
#print axioms chain_scheduled_upper_emit
#print axioms scheduledUpperSend.of_parts
#print axioms scheduledUpperSend.of_emit_through
#print axioms scheduledUpperSend.write_lengths
#print axioms scheduledUpperSend.keeps_history
#print axioms scheduledUpperReserve.of_parts
#print axioms scheduledUpperReserve.keeps_history
#print axioms scheduledUpperRetry.keeps_history
#print axioms chainScheduleApi.call_reserve_upper
#print axioms chainScheduleApi.call_send_upper
#print axioms Reach.withScheduleCalls
#print axioms chain_schedule_reach

end Machines.Calls
