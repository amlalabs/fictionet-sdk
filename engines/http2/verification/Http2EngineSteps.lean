import Http2EngineSweep

/-! # The translated steps refine the spec's

For each input the translated `Http2::step` takes (engines/http2/src), from
every state the relation `Represents` holds in: the step returns, it is a
spec step (`Interface.Submission`, with the accepted result), and the
relation holds after it. Reached states also keep the spec's memory bound,
by the spec's own `Memory.step_bounded`.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineTable Http2EngineSweep
open Http2Spec Http2Spec.Interface

namespace Http2EngineSteps

/-- The spec input a translated input stands for. -/
def input : fictionet_engine_http2.Input → Interface.Input
  | .Tick ms => .tick ms.val
  | .RttEstimate ms => .rttEstimate ms.val
  | .SettingsTimeout => .settingsTimeout
  | .DrainWire => .drainWire
  | .DrainEvent => .drainEvent
  | .DrainFields => .drainFields
  | .DecoderError e => .decoderError (code e)
  | .CompressionFailure => .compressionFailure
  | .Ping data => .ping (data.val.map octet)
  | .EndStream id => .endStream id.val
  | .Closed id => .closed id.val
  | .TunnelConnected id => .tunnelConnected id.val

/-! ## The ring -/

theorem ring_place (n h i : Nat) (hh : h < n) (hi : i < n) :
    (if i < n - h then h + i else i - (n - h)) = (h + i) % n := by
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem pop_spec {T : Type} (r : Fifo T) (xs : List T) (h : RingHolds r xs) :
    ∃ r', fictionet_engine_http2.ring.Ring.pop r = ok (xs.head?, r') ∧ RingHolds r' xs.tail ∧
      r'.slots.val.length = r.slots.val.length := by
  unfold fictionet_engine_http2.ring.Ring.pop
  cases xs with
  | nil =>
    have hl : r.len = 0#usize := UScalar.eq_of_val_eq (by rw [h.len]; rfl)
    refine ⟨r, by simp [hl], h, rfl⟩
  | cons y ys =>
    have hn : r.len ≠ 0#usize := by
      intro e; have := congrArg UScalar.val e; rw [h.len] at this; simp at this
    have hpos : 0 < r.slots.val.length := by have := h.fits; simp at this; omega
    have hhead : r.head.val < r.slots.val.length := by
      rcases h.head with hh | hh
      · exact hh
      · omega
    have hy := h.items 0 (by simp)
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hhead, List.getElem_cons_zero] at hy
    have hidx : r.head.val < r.slots.val.length := hhead
    have hget : r.slots.val[r.head.val] = some y := by
      rw [List.getElem?_eq_getElem hidx] at hy; exact Option.some.inj hy
    obtain ⟨i, hi, hiv⟩ := usize_add r.head 1#usize (by
      have := r.slots.property; simp; scalar_tac)
    replace hiv : i.val = r.head.val + 1 := by rw [hiv]; rfl
    obtain ⟨l, hl, hlv⟩ := usize_sub r.len 1#usize (by rw [h.len]; simp)
    replace hlv : l.val = ys.length := by rw [hlv, h.len]; simp
    have hset : (alloc.vec.Vec.set r.slots r.head none).val = r.slots.val.set r.head.val none := by
      simp [alloc.vec.Vec.set_val_eq]
    have hfits := h.fits
    simp only [List.length_cons] at hfits
    have hmod : ∀ k (hk : k < ys.length),
        (alloc.vec.Vec.set r.slots r.head none).val[(r.head.val + (k + 1)) % r.slots.val.length]? =
          some (some ys[k]) := by
      intro k hk
      have hk' := h.items (k + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at hk'
      rw [hset, List.getElem?_set_ne]
      · exact hk'
      · intro e
        by_cases hb : r.head.val + (k + 1) < r.slots.val.length
        · rw [Nat.mod_eq_of_lt hb] at e; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e; omega
    have hstep : ∀ c : Usize, c.val = r.slots.val.length →
        (if i = c then ok 0#usize else ok i : Result Usize) =
          ok (if r.head.val + 1 = r.slots.val.length then 0#usize else i) := by
      intro c hc
      by_cases hw : r.head.val + 1 = r.slots.val.length
      · have : i = c := UScalar.eq_of_val_eq (by rw [hiv, hc]; exact hw)
        simp [this, hw]
      · have : i ≠ c := fun e => hw (by have := congrArg UScalar.val e; omega)
        simp [this, hw]
    have hrun : fictionet_engine_http2.ring.Ring.pop r = ok (some y,
        ⟨alloc.vec.Vec.set r.slots r.head none,
          if r.head.val + 1 = r.slots.val.length then 0#usize else i, l⟩) := by
      unfold fictionet_engine_http2.ring.Ring.pop
      simp [hn, Http2EngineTable.index_mut_ok _ _ hidx, hget, core.option.Option.take, hi, hl]
      rw [hstep _ (by simp)]
      simp only [bind_ok]
    refine ⟨⟨alloc.vec.Vec.set r.slots r.head none,
      if r.head.val + 1 = r.slots.val.length then 0#usize else i, l⟩, hrun, ?_, by simp [hset]⟩
    refine ⟨by simp [hlv], by simp only [List.tail_cons, hset, List.length_set]; omega, ?_,
      fun k hk => ?_⟩
    · left; simp only [hset, List.length_set]; split
      · exact hpos
      · omega
    · simp only [List.tail_cons] at hk ⊢
      have := hmod k hk
      simp only [List.length_set, hset] at this ⊢
      split
      · rename_i hw
        rw [show (r.head.val + (k + 1)) % r.slots.val.length = k % r.slots.val.length by
          rw [show r.head.val + (k + 1) = k + r.slots.val.length by omega, Nat.add_mod_right]]
          at this
        simpa using this
      · rw [show r.head.val + (k + 1) = i.val + k by omega] at this
        exact this

/-- Received content, empty: unchanged by the per-step cleanup of failed
streams (`contentAfter` on an input that carries no content). -/
theorem content_empty (s : Interface.State) (i : Interface.Input) (c' : Connection)
    (c : Std.ExtTreeMap Nat Bytes compare) (hc : s.content = .finite c)
    (hcn : ∀ k : Nat, c[k]? = none)
    (hi : ∀ f d, i ≠ .receive f d) (hd : ∀ id n, i ≠ .deliver id n) :
    contentAfter s i c' = s.content := by
  rw [hc]
  cases i <;> first
    | exact absurd rfl (hi _ _)
    | exact absurd rfl (hd _ _)
    | (simp only [contentAfter, Records.change, hc]
       congr 1
       apply Std.ExtTreeMap.ext_getElem?
       intro k
       rw [Std.ExtTreeMap.getElem?_filterMap', hcn]
       rfl)

/-- The spec's result for a step that changes only the connection record
`c'` and queues nothing. -/
theorem attempted_quiet (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) (i : Interface.Input) (c' : Connection)
    (hatt : attempted {} a i = { a with
      engine := c'
      wire := if c'.failure.isSome = true ∧ a.engine.failure = none then
          (if a.prefaceDrained = false then a.wire.take 1 else []) else a.wire
      fragments := if c'.failure.isSome = true ∨ c'.transportClosed = true then []
        else if (c'.block = none ∨ c'.failure.isSome = true) ∨ c'.transportClosed = true then []
        else a.fragments
      content := contentAfter { a with wire := [], events := [], processFields := [] } i c'
      prefaceDrained := a.prefaceDrained || i == Input.drainWire })
    (hfail : c'.failure = a.engine.failure)
    (hi : ∀ f d, i ≠ .receive f d) (hd : ∀ id n, i ≠ .deliver id n) (hw : i ≠ .drainWire) :
    attempted {} a i = { a with engine := c' } := by
  rw [hatt]
  obtain ⟨c, hc, hcn⟩ := h.content
  have hcontent := content_empty { a with wire := [], events := [], processFields := [] } i c' c
    hc hcn hi hd
  simp only at hcontent
  rw [hcontent, h.fragments, hfail]
  have hpd : (a.prefaceDrained || i == Input.drainWire) = a.prefaceDrained := by
    cases hp : a.prefaceDrained
    · simp only [Bool.false_or, beq_eq_false_iff_ne]; exact hw
    · rfl
  rw [hpd]
  cases hf : a.engine.failure <;> simp

theorem not_receive_tick (ms : Nat) : ∀ f d, Interface.Input.tick ms ≠ .receive f d := by
  intro f d h; cases h

/-- RFC 9113 section 6.5.3: a new round-trip estimate from the transport. -/
theorem rtt_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) (ms : U64) :
    ∃ x' a', fictionet_engine_http2.Http2.step x (.RttEstimate ms) = ok (true, x') ∧
      Submission a (input (.RttEstimate ms)) true a' ∧ Represents bytes x' a' := by
  have hatt : attempted {} a (.rttEstimate ms.val) =
      { a with engine := { a.engine with rtt := ms.val } } := by
    apply attempted_quiet bytes x a h _ { a.engine with rtt := ms.val } ?_ rfl (by intro f d e; cases e)
      (by intro id n e; cases e) (by intro e; cases e)
    simp [attempted, baseAdvance, enqueue]
  have hrep : Represents bytes { x with rtt := ms } { a with engine := { a.engine with rtt := ms.val } } :=
    { h with rtt := rfl }
  obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes _ _ hrep
  refine ⟨x2, _, ?_, ⟨{}, ?_, ?_⟩, hrep2⟩
  · simp [fictionet_engine_http2.Http2.step, hsw]
  · simp [admitted, Input.localSubmission, input]
  · simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, input, hatt]

theorem state_ext {s t : Interface.State} (e1 : s.engine = t.engine)
    (e2 : s.authorities = t.authorities) (e3 : s.wire = t.wire) (e4 : s.events = t.events)
    (e5 : s.processFields = t.processFields) (e6 : s.fragments = t.fragments)
    (e7 : s.content = t.content) (e8 : s.prefaceDrained = t.prefaceDrained)
    (e9 : s.outputLimit = t.outputLimit) (e10 : s.blockLimit = t.blockLimit)
    (e11 : s.streamLimit = t.streamLimit) (e12 : s.receiveLimit = t.receiveLimit)
    (e13 : s.outputByteLimit = t.outputByteLimit) : s = t := by
  cases s; cases t; simp_all

/-- RFC 9113 sections 5.4.2, 6.5.3 and 6.8: milliseconds pass on the
connection's clock; a failed connection's clock stops. The clock is a
64-bit count: the sum stays below 2^64 (about 584 million years). -/
theorem tick_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) (ms : U64) (fits : x.now.val + ms.val ≤ U64.max) :
    ∃ x' a', fictionet_engine_http2.Http2.step x (.Tick ms) = ok (true, x') ∧
      Submission a (input (.Tick ms)) true a' ∧ Represents bytes x' a' := by
  cases hf : x.failure with
  | some e =>
    have hfa : a.engine.failure = some (code e) := by rw [h.failure, hf]; rfl
    have hatt : attempted {} a (.tick ms.val) = a := by
      have := attempted_quiet bytes x a h (.tick ms.val) a.engine ?_ rfl (by intro f d e; cases e)
        (by intro id n e; cases e) (by intro e; cases e)
      · exact this
      simp [attempted, baseAdvance, enqueue, Advance, hfa]
      rw [← hfa]
    obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes ({ x with now := x.now } : Conn B) a h
    refine ⟨x2, _, ?_, ⟨{}, ?_, ?_⟩, hrep2⟩
    · have hx : x = { x with failure := some e } := by cases x; simp_all
      rw [hx] at hsw
      simp [fictionet_engine_http2.Http2.step, hf, hsw]
    · simp [admitted, Input.localSubmission, input]
    · simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, input, hatt]
  | none =>
    have hfa : a.engine.failure = none := by rw [h.failure, hf]; rfl
    obtain ⟨n, hn, hnv⟩ := ok_of_spec (U64.add_spec (x := x.now) (y := ms) fits)
    let c' : Connection := { a.engine with now := a.engine.now + ms.val }
    have hatt : attempted {} a (.tick ms.val) = { a with engine := c' } := by
      apply attempted_quiet bytes x a h _ c' ?_ rfl (by intro f d e; cases e)
        (by intro id n e; cases e) (by intro e; cases e)
      simp [attempted, baseAdvance, enqueue, Advance, hfa, c']
    have hrep : Represents bytes { x with now := n } { a with engine := c' } :=
      { h with now := by simp [c', h.now, hnv] }
    obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes _ _ hrep
    refine ⟨x2, _, ?_, ⟨{}, ?_, ?_⟩, hrep2⟩
    · simp only [hf] at hsw
      simp [fictionet_engine_http2.Http2.step, hf, hn, hsw]
    · simp [admitted, Input.localSubmission, input]
    · simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, input, hatt]

/-- RFC 9113 section 4.3: the driver took the oldest completed field block.
No step of this engine queues one yet, so the queue stays empty. -/
theorem drain_fields_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    ∃ x' a', fictionet_engine_http2.Http2.step x .DrainFields = ok (true, x') ∧
      Submission a (input .DrainFields) true a' ∧ Represents bytes x' a' := by
  have hatt : attempted {} a .drainFields = a := by
    obtain ⟨c, hc, hcn⟩ := h.content
    have hcontent := content_empty a .drainFields a.engine c hc hcn
      (by intro f d e; cases e) (by intro id n e; cases e)
    simp only [attempted, baseAdvance, enqueue] at hcontent ⊢
    apply state_ext <;> simp [hcontent, h.processFields, h.fragments]
    intro h1 h2; rw [h2] at h1; simp at h1
  obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes x a h
  refine ⟨x2, _, ?_, ⟨{}, ?_, ?_⟩, hrep2⟩
  · simp [fictionet_engine_http2.Http2.step, hsw]
  · simp [admitted, Input.localSubmission, input]
  · simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, input, hatt]

end Http2EngineSteps
