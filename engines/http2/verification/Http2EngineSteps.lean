import Http2EngineSweep
import Http2EngineClassify

/-! # The translated steps refine the spec's

For each input the translated `Http2::step` takes (engines/http2/src), from
every state the relation `Represents` holds in: the step returns, it is the
spec's `advance` with the default options (`Taken`, an accepted
`Interface.Submission`), and the
relation holds after it. The inputs here are not local submissions, so the
spec accepts each of them in every state (`admitted`); the engine accepts
each of them too, so the refusal side is empty. Reached states also keep the
spec's memory bound, by the spec's own `Memory.step_bounded`.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineTable Http2EngineSweep
open Http2Spec Http2Spec.Interface

namespace Http2EngineSteps

/-- The spec input a translated input stands for. -/
def input : fictionet_engine_http2.Input → Interface.Input
  | .SendHeaders id last octets lengths =>
    .sendHeaders id.val last (Http2EngineClassify.fieldsOf octets lengths)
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
      simp [hn, index_mut_ok _ _ hidx, hget, core.option.Option.take, hi, hl]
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

/-! ## Content and the per-step cleanup -/

theorem lookup_same (a : Interface.State) (c' : Connection) (hr : c'.role = a.engine.role)
    (hs : c'.streams = a.engine.streams) (hl : c'.localHigh = a.engine.localHigh)
    (hh : c'.remoteHigh = a.engine.remoteHigh) (k : Nat) : Lookup c' k = Lookup a.engine k := by
  unfold Lookup Local
  rw [hr, hs, hl, hh]

/-- `contentAfter` on an input that carries no content, with the stream
records unchanged: each failed stream's content is already empty, so the
content is unchanged. -/
theorem content_same (bytes : B → List UInt8) (h : Represents bytes x a) (s : Interface.State)
    (hsc : s.content = a.content) (i : Interface.Input) (c' : Connection)
    (hi : ∀ f d, i ≠ .receive f d) (hd : ∀ id n, i ≠ .deliver id n)
    (hl : ∀ k, Lookup c' k = Lookup a.engine k) :
    ContentIs x.streams x.arena (contentAfter s i c') ∧
      ∀ k, (contentAfter s i c') k = a.content k := by
  obtain ⟨⟨m, hm, -⟩, hcon⟩ := h.content
  have hget : ∀ k, (contentAfter s i c') k = a.content k := by
    intro k
    have hplain : contentAfter s i c' =
        s.content.change (fun id bytes => if (Lookup c' id).failed then [] else bytes) := by
      cases i <;> first
        | exact absurd rfl (hi _ _)
        | exact absurd rfl (hd _ _)
        | rfl
    rw [hplain, Records.get_change _ _ _ (by intro _; split <;> rfl), hsc, hl]
    split
    · rename_i hf; exact (h.failedEmpty k hf).symm
    · rfl
  refine ⟨⟨?_, fun k => by rw [hget]; exact hcon k⟩, hget⟩
  have hplain : contentAfter s i c' =
      s.content.change (fun id bytes => if (Lookup c' id).failed then [] else bytes) := by
    cases i <;> first
      | exact absurd rfl (hi _ _)
      | exact absurd rfl (hd _ _)
      | rfl
  rw [hplain]
  exact FiniteNormal.change ⟨m, by rw [hsc, hm]⟩ _

theorem state_ext {s t : Interface.State} (e1 : s.engine = t.engine)
    (e2 : s.authorities = t.authorities) (e3 : s.wire = t.wire) (e4 : s.events = t.events)
    (e5 : s.processFields = t.processFields) (e6 : s.fragments = t.fragments)
    (e7 : s.content = t.content) (e8 : s.prefaceDrained = t.prefaceDrained)
    (e9 : s.outputLimit = t.outputLimit) (e10 : s.blockLimit = t.blockLimit)
    (e11 : s.streamLimit = t.streamLimit) (e12 : s.receiveLimit = t.receiveLimit)
    (e13 : s.outputByteLimit = t.outputByteLimit) : s = t := by
  cases s; cases t; simp_all

/-- The fragments a step keeps when it opens and closes no block and fails
nothing: those before. -/
theorem fragments_same (bytes : B → List UInt8) (h : Represents bytes x a) (c' : Connection)
    (hb : c'.block = a.engine.block) (hf : c'.failure = a.engine.failure)
    (ht : c'.transportClosed = a.engine.transportClosed) (p q : Prop) [Decidable p] [Decidable q]
    (hp : p ↔ (c'.failure.isSome = true ∨ c'.transportClosed = true))
    (hq : q ↔ ((c'.block = none ∨ c'.failure.isSome = true) ∨ c'.transportClosed = true)) :
    (if p then {} else if q then {} else a.fragments) = a.fragments := by
  split
  · rename_i e; rw [hp, hf, ht] at e
    exact (h.fragmentsClear (Or.inr e)).symm
  · split
    · rename_i _ e; rw [hq, hb, hf, ht] at e
      rcases e with (e | e) | e
      · exact (h.fragmentsClear (Or.inl e)).symm
      · exact (h.fragmentsClear (Or.inr (Or.inl e))).symm
      · exact (h.fragmentsClear (Or.inr (Or.inr e))).symm
    · rfl


/-- The spec result of an input that changes the connection record to `c'`
and nothing else: the same state with that record (`attempted`, with the
per-step content cleanup a no-op and no fragments to drop). -/
theorem quiet_failedEmpty (bytes : B → List UInt8) (h : Represents bytes x a) (c' : Connection)
    (r : Records Bytes) (hl : ∀ k, Lookup c' k = Lookup a.engine k) (hget : ∀ k, r k = a.content k) :
    ∀ k, (Lookup c' k).failed = true → r k = [] := by
  intro k hf; rw [hget]; rw [hl] at hf; exact h.failedEmpty k hf

/-- RFC 9113 section 6.5.3: a new round-trip estimate from the transport. -/
theorem rtt_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) (ms : U64) :
    ∃ x' a', fictionet_engine_http2.Http2.step x (.RttEstimate ms) = ok (true, x') ∧
      Taken a (input (.RttEstimate ms)) a' ∧ Represents bytes x' a' := by
  let c' : Connection := { a.engine with rtt := ms.val }
  let s0 : Interface.State := { a with wire := [], events := [], processFields := [] }
  have hl : ∀ k, Lookup c' k = Lookup a.engine k := lookup_same a c' rfl rfl rfl rfl
  obtain ⟨hcont, hget⟩ := content_same bytes h s0 rfl (.rttEstimate ms.val) c'
    (by intro f d e; cases e) (by intro _ _ e; cases e) hl
  let a1 : Interface.State := { a with engine := c', content := contentAfter s0 (.rttEstimate ms.val) c' }
  have hatt : attempted {} a (.rttEstimate ms.val) = a1 := by
    apply state_ext <;> simp [attempted, baseAdvance, enqueue, a1, c', s0]
    all_goals first
      | (intro h1 h2; rw [h2] at h1; simp at h1)
      | exact fragments_same bytes h a.engine rfl rfl rfl _ _ Iff.rfl Iff.rfl
  have hrep : Represents bytes { x with rtt := ms } a1 :=
    { h with
      rtt := rfl
      content := hcont
      failedEmpty := quiet_failedEmpty bytes h c' _ hl hget }
  obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes _ _ hrep
  have hin : ms.val ≤ clockMax := by simp only [clockMax]; scalar_tac
  refine ⟨x2, _, ?_, ⟨?_, ?_⟩, hrep2⟩
  · simp [fictionet_engine_http2.Http2.step, hsw]
  · simp [engineOptions, admitted, Input.localSubmission, input, hin]
  · simp [engineOptions, advance, admitted, Input.localSubmission, proposed, Input.peerDriven,
      input, hatt, hin]

/-- `u64::MAX - now` never fails. -/
theorem max_sub (n : U64) :
    ∃ m : U64, core.num.U64.MAX - n = ok m ∧ m.val = U64.max - n.val := by
  have hn : n.val ≤ U64.max := by scalar_tac
  have hmax : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
  obtain ⟨m, hm, hv⟩ := ok_of_spec (UScalar.sub_spec (x := core.num.U64.MAX) (y := n)
    (by rw [hmax]; exact hn))
  exact ⟨m, hm, by rw [hv.1, hmax]⟩

/-- The 64-bit clock limit of the translation is the spec's `clockMax`. -/
theorem u64_max_eq : U64.max = clockMax := by
  simp [U64.max, clockMax, U64.numBits]

/-- `Http2::tick` on a failed connection: the clock has stopped. -/
theorem tick_failed (x : Conn B) (ms : U64) (e : fictionet_engine_http2.ErrorCode)
    (hf : x.failure = some e) :
    fictionet_engine_http2.Http2.tick x ms = ok (true, x) := by
  simp [fictionet_engine_http2.Http2.tick, hf]

/-- `Http2::tick` inside the clock: the clock moves by the whole amount. -/
theorem tick_inside (x : Conn B) (ms : U64) (hf : x.failure = none)
    (room : x.now.val + ms.val ≤ U64.max) :
    ∃ n : U64, fictionet_engine_http2.Http2.tick x ms = ok (true, { x with now := n }) ∧
      n.val = x.now.val + ms.val := by
  obtain ⟨m, hm, hmv⟩ := max_sub x.now
  obtain ⟨n, hn, hnv⟩ := ok_of_spec (U64.add_spec (x := x.now) (y := ms) room)
  have hle : ms.val ≤ m.val := by omega
  refine ⟨n, ?_, hnv⟩
  simp [fictionet_engine_http2.Http2.tick, hf, hm, hle, hn]

/-- `Http2::tick` past the clock: refused, nothing changes. -/
theorem tick_outside (x : Conn B) (ms : U64) (hf : x.failure = none)
    (past : U64.max < x.now.val + ms.val) :
    fictionet_engine_http2.Http2.tick x ms = ok (false, x) := by
  obtain ⟨m, hm, hmv⟩ := max_sub x.now
  have hb : x.now.val ≤ U64.max := by scalar_tac
  have hgt : ¬ ms.val ≤ m.val := by omega
  simp [fictionet_engine_http2.Http2.tick, hf, hm, hgt]

/-- RFC 9113 sections 5.4.2, 6.5.3 and 6.8: milliseconds pass on the
connection's clock; a failed connection's clock stops. The clock is a
64-bit count of milliseconds (owner decision 1): a tick that keeps it within
2^64 - 1, or any tick on a failed connection, is taken. -/
theorem tick_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) (ms : U64)
    (inside : x.failure = none → x.now.val + ms.val ≤ U64.max) :
    ∃ x' a', fictionet_engine_http2.Http2.step x (.Tick ms) = ok (true, x') ∧
      Taken a (input (.Tick ms)) a' ∧ Represents bytes x' a' := by
  let s0 : Interface.State := { a with wire := [], events := [], processFields := [] }
  cases hf : x.failure with
  | some e =>
    have hfa : a.engine.failure = some (code e) := by rw [h.failure, hf]; rfl
    have hl : ∀ k, Lookup a.engine k = Lookup a.engine k := fun _ => rfl
    obtain ⟨hcont, hget⟩ := content_same bytes h s0 rfl (.tick ms.val) a.engine
      (by intro f d e; cases e) (by intro _ _ e; cases e) hl
    let a1 : Interface.State := { a with content := contentAfter s0 (.tick ms.val) a.engine }
    have hatt : attempted {} a (.tick ms.val) = a1 := by
      apply state_ext <;> simp [attempted, baseAdvance, enqueue, Advance, hfa, a1, s0]
      · rw [← hfa]
      · refine Eq.symm (h.fragmentsClear ?_); simp [hfa]
    have hrep : Represents bytes x a1 :=
      { h with content := hcont, failedEmpty := quiet_failedEmpty bytes h a.engine _ hl hget }
    obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes _ _ hrep
    refine ⟨x2, _, ?_, ⟨?_, ?_⟩, hrep2⟩
    · simp [fictionet_engine_http2.Http2.step, tick_failed x ms e hf, hsw]
    · simp [engineOptions, admitted, Input.localSubmission, input, hfa]
    · simp [engineOptions, advance, admitted, Input.localSubmission, proposed, Input.peerDriven,
        input, hatt, hfa]
  | none =>
    have hfa : a.engine.failure = none := by rw [h.failure, hf]; rfl
    have room := inside hf
    obtain ⟨n, hn, hnv⟩ := tick_inside x ms hf room
    let c' : Connection := { a.engine with now := a.engine.now + ms.val }
    have hl : ∀ k, Lookup c' k = Lookup a.engine k := lookup_same a c' rfl rfl rfl rfl
    obtain ⟨hcont, hget⟩ := content_same bytes h s0 rfl (.tick ms.val) c'
      (by intro f d e; cases e) (by intro _ _ e; cases e) hl
    let a1 : Interface.State := { a with engine := c', content := contentAfter s0 (.tick ms.val) c' }
    have hatt : attempted {} a (.tick ms.val) = a1 := by
      apply state_ext <;> simp [attempted, baseAdvance, enqueue, Advance, hfa, a1, c', s0]
      split_ifs <;> first | rfl | (symm; apply h.fragmentsClear; simp_all)
    have hrep : Represents bytes { x with now := n } a1 :=
      { h with
        now := by simp [a1, c', h.now, hnv]
        content := hcont
        failedEmpty := quiet_failedEmpty bytes h c' _ hl hget }
    obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes _ _ hrep
    have hin : a.engine.now + ms.val ≤ clockMax := by rw [h.now, ← u64_max_eq]; exact room
    refine ⟨x2, _, ?_, ⟨?_, ?_⟩, hrep2⟩
    · simp [fictionet_engine_http2.Http2.step, hn, hsw]
    · simp [engineOptions, admitted, Input.localSubmission, input, hin]
    · simp [engineOptions, advance, admitted, Input.localSubmission, proposed, Input.peerDriven,
        input, hatt, hin]

/-- Owner decision 1, fail closed: on a live connection, a tick that would
carry the 64-bit clock past 2^64 - 1 is refused by the engine with its state
unchanged, and by the spec under every option set. -/
theorem tick_refused (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) (ms : U64) (hf : x.failure = none)
    (past : U64.max < x.now.val + ms.val) :
    fictionet_engine_http2.Http2.step x (.Tick ms) = ok (false, x) ∧
      ∀ o, admitted o a (input (.Tick ms)) = false := by
  have hfa : a.engine.failure = none := by rw [h.failure, hf]; rfl
  refine ⟨by simp [fictionet_engine_http2.Http2.step, tick_outside x ms hf past], fun o => ?_⟩
  have hout : clockMax < a.engine.now + ms.val := by rw [h.now, ← u64_max_eq]; exact past
  have out : (input (.Tick ms)).supported a = false := by
    simp only [input, Input.supported, hfa, Option.isSome_none, Bool.false_or,
      decide_eq_false_iff_not, Nat.not_le]
    exact hout
  simp only [admitted, out, Bool.false_and]


/-- Dropping the oldest completed block drops its payload from the queued
octets (`queuedBytes`). -/
theorem queued_drop_block (a : Interface.State) :
    queuedBytes a = queuedBytes { a with processFields := a.processFields.drop 1 } +
      a.processFields.head?.getD 0 := by
  simp only [queuedBytes]
  cases hp : a.processFields <;> simp
  omega

/-- RFC 9113 section 4.3: the driver took the oldest completed field block,
already decoded; its payload leaves the queued octets. -/
theorem drain_fields_refines (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    ∃ x' a', fictionet_engine_http2.Http2.step x .DrainFields = ok (true, x') ∧
      Taken a (input .DrainFields) a' ∧ Represents bytes x' a' := by
  obtain ⟨bs, hbs, hab⟩ := h.processFields
  obtain ⟨r', hpop, hr', hlen⟩ := pop_spec x.blocks bs hbs
  have hl : ∀ k, Lookup a.engine k = Lookup a.engine k := fun _ => rfl
  obtain ⟨hcont, hget⟩ := content_same bytes h a rfl .drainFields a.engine
    (by intro f d e; cases e) (by intro _ _ e; cases e) hl
  let a1 : Interface.State := { a with processFields := a.processFields.drop 1, content := contentAfter a .drainFields a.engine }
  have hatt : attempted {} a .drainFields = a1 := by
    apply state_ext <;> simp [attempted, baseAdvance, enqueue, a1]
    · intro h1 h2; rw [h2] at h1; simp at h1
    · intro hc; refine Eq.symm (h.fragmentsClear ?_); rcases hc with (e | e) | e <;> simp [e]
  have hpf : a1.processFields = bs.tail.map (·.val) := by
    simp only [a1, hab]
    cases bs <;> rfl
  have hq := queued_drop_block a
  have hhead : a.processFields.head?.getD 0 = ((bs.head?).map (·.val)).getD 0 := by
    rw [hab, List.head?_map]
  have hqa1 : queuedBytes a1 = queuedBytes { a with processFields := a.processFields.drop 1 } := rfl
  obtain ⟨q, hdrain, hqv⟩ : ∃ q : U64, fictionet_engine_http2.Http2.drain_fields x =
      ok { x with queued_bytes := q, blocks := r' } ∧ q.val = queuedBytes a1 := by
    unfold fictionet_engine_http2.Http2.drain_fields
    cases bs with
    | nil =>
      refine ⟨x.queued_bytes, by simp [hpop], ?_⟩
      rw [h.queuedBytes, hqa1]; simp at hhead; omega
    | cons b rest =>
      simp at hhead
      have hle : b.val ≤ x.queued_bytes.val := by rw [h.queuedBytes]; omega
      obtain ⟨q, hqr, hqv⟩ := ok_of_spec (UScalar.sub_spec (x := x.queued_bytes) (y := b) hle)
      refine ⟨q, by simp [hpop, hqr], ?_⟩
      rw [hqv.1, h.queuedBytes, hqa1]; omega
  have hrep : Represents bytes { x with queued_bytes := q, blocks := r' } a1 :=
    { h with
      content := hcont
      failedEmpty := quiet_failedEmpty bytes h a.engine _ hl hget
      processFields := ⟨bs.tail, hr', hpf⟩
      queuedBytes := hqv
      queuedRoom := by
        show q.val + (if x.failure.isNone then 8 else 0) ≤ 2 ^ 63
        have h1 := h.queuedRoom
        have h2 : q.val ≤ x.queued_bytes.val := by rw [hqv, hqa1, h.queuedBytes, hq]; omega
        omega
      blockRoom := by rw [hlen]; exact h.blockRoom }
  obtain ⟨x2, hsw, hrep2⟩ := represents_sweep bytes _ a1 hrep
  refine ⟨x2, _, ?_, ⟨?_, ?_⟩, hrep2⟩
  · simp [fictionet_engine_http2.Http2.step, hdrain, hsw]
  · simp [engineOptions, admitted, Input.localSubmission, input]
  · simp [engineOptions, advance, admitted, Input.localSubmission, proposed, Input.peerDriven, input, hatt]

end Http2EngineSteps
