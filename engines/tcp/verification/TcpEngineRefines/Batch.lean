import TcpEngineRefines.Trunk
import TcpEngineRefines.TcbReads

/-! # The end of a reception batch (`hold_acks(false)`, `finishBatch`)

RFC 9293 section 3.10.7.4 and RFC 1122 section 4.2.3.2: segments an arrival
deferred while more arrivals of the same batch were waiting are released
when the batch ends, each carrying the current acknowledgment and window
(`TcpSpec.holdAcks false`). The engine rewrites them in their own array
and marks them released (`releasing`); `finish_effects` queues them ahead
of the event's own effects.

- `hold_acks_loop1_spec`: the translated loop rewrites exactly the first
  `deferred_len` slots, each present segment by `relabel`.
- `hold_release_mid`: from the relation in the middle of an event with
  nothing released yet, `hold_acks(false)` gives the relation with the
  spec's `holdAcks false`: the TCB with no deferred segment and no batch,
  and the released segments `TcpSpec.released t` ahead of the staged
  effects.
- `finish_batch_core`: the `finishBatch` event's core, `stepCore t c
  .finishBatch`, from the start of an event.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

theorem syn_bit : ∀ x : Fin 256, ((x.val &&& 2) != 0) = x.val.testBit 1 := by decide +kernel

/-- `has(flags, SYN)` reads the SYN bit (`flags`, bit 1). -/
theorem has_syn (f : U8) : rules.has f fictionet_proto_tcp.tcp.flags.SYN = ok (f.val.testBit 1) := by
  have e : fictionet_proto_tcp.tcp.flags.SYN = 2#u8 := by
    unfold fictionet_proto_tcp.tcp.flags.SYN; rfl
  unfold rules.has
  rw [e]
  simp only [lift, bind_ok]
  congr 1
  have hf : f.val < 256 := by have := f.hBounds; simp only [UScalarTy.numBits] at this; omega
  have key := syn_bit ⟨f.val, hf⟩
  simp only at key
  rw [← key]
  have iff : (f &&& 2#u8) = 0#u8 ↔ (f.val &&& 2) = 0 := by
    constructor
    · intro h
      have := congrArg UScalar.val h
      rw [UScalar.val_and] at this
      exact this
    · intro h
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and]
      exact h
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, iff]

/-- One released segment: the ACK and window `hold_acks(false)` writes. -/
def relabel (ack : U32) (sw w : U64) (s : types.Segment B) : types.Segment B :=
  { s with ack, window := if s.flags.val.testBit 1 then UScalar.cast .U16 sw else UScalar.cast .U16 w }

/-- The translated loop of `hold_acks(false)` rewrites the slots from `i1`
to `i` and leaves every other slot. -/
theorem hold_acks_loop1_spec (i : Usize) (ack : U32) (sw w : U64) (hi : i.val ≤ DEFER.val) :
    ∀ (d : Nat) (a : Array (Option (types.Segment B)) DEFER) (i1 : Usize),
      i.val - i1.val = d → i1.val ≤ i.val →
      ∃ a', rules.TcpConnection.hold_acks_loop1 a i ack sw w i1 = ok a' ∧
        ∀ j, a'.val[j]? =
          if i1.val ≤ j ∧ j < i.val then (a.val[j]?).map (Option.map (relabel ack sw w))
          else a.val[j]? := by
  intro d
  induction d with
  | zero =>
    intro a i1 hd hle
    unfold rules.TcpConnection.hold_acks_loop1
    have : ¬ i1 < i := by intro h; have : i1.val < i.val := h; omega
    simp only [this, ↓reduceIte]
    refine ⟨a, rfl, fun j => ?_⟩
    have : ¬ (i1.val ≤ j ∧ j < i.val) := by omega
    simp only [this, ↓reduceIte]
  | succ d ih =>
    intro a i1 hd hle
    unfold rules.TcpConnection.hold_acks_loop1
    have hlt : i1 < i := by show i1.val < i.val; omega
    have len : a.val.length = DEFER.val := a.property
    obtain ⟨p, hm, ho, hb⟩ := TableProofs.ok_of_spec
      (Array.index_mut_usize_spec a i1 (by show i1.val < a.val.length; rw [len]; omega))
    obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i1) (y := 1#usize)
      (by have := DEFER.hBounds; scalar_tac))
    have i2v : i2.val = i1.val + 1 := by rw [hi2v]; rfl
    simp only [hlt, ↓reduceIte, hm, bind_ok]
    obtain ⟨o, back⟩ := p
    simp only at ho hb
    simp only [bind_ok, hi2]
    obtain ⟨a', ha', hj⟩ := ih (back (o.map (relabel ack sw w))) i2 (by omega) (by omega)
    refine ⟨a', Eq.trans ?_ ha', fun j => ?_⟩
    · show (do
          let o1 ← (match o with
            | none => (ok none : Result (Option (types.Segment B)))
            | some s => do
              let b ← rules.has s.flags fictionet_proto_tcp.tcp.flags.SYN
              let i2 ← if b then ok (UScalar.cast .U16 sw) else ok (UScalar.cast .U16 w)
              ok (some { s with ack, window := i2 }))
          rules.TcpConnection.hold_acks_loop1 (back o1) i ack sw w i2) = _
      cases o with
      | none => simp
      | some s =>
        simp only [has_syn, bind_ok]
        cases hs : s.flags.val.testBit 1 <;> simp [relabel, hs]
    rw [hj j, hb, Array.set_val_eq]
    have hl : i1.val < a.val.length := by rw [len]; omega
    by_cases hji : j = i1.val
    · subst hji
      simp only [List.getElem?_set_self hl, ho, List.getElem?_eq_getElem hl, Option.map_some]
      have c3 : ¬ i2.val ≤ i1.val := by omega
      have c4 : i1.val < i.val := by omega
      simp [c3, c4]
    · rw [List.getElem?_set_ne (fun h => hji h.symm)]
      by_cases hc : i1.val ≤ j ∧ j < i.val
      · have hc2 : i2.val ≤ j ∧ j < i.val := by omega
        simp only [hc, hc2]
      · by_cases hc2 : i2.val ≤ j ∧ j < i.val
        · exact absurd ⟨by omega, hc2.2⟩ hc
        · simp only [hc, hc2, ↓reduceIte]

theorem filterMap_map_option {α β : Type} (f : α → β) :
    ∀ l : List (Option α), (l.map (Option.map f)).filterMap id = (l.filterMap id).map f := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp_all

/-- After the loop, the first `len` slots are the old ones relabeled. -/
theorem taken_relabel (a a' : Array (Option (types.Segment B)) DEFER) (len : Usize)
    (ack : U32) (sw w : U64)
    (h : ∀ j, a'.val[j]? =
      if 0 ≤ j ∧ j < len.val then (a.val[j]?).map (Option.map (relabel ack sw w)) else a.val[j]?) :
    taken a' len = (taken a len).map (relabel ack sw w) ∧
      a'.val.drop len.val = a.val.drop len.val := by
  have htake : a'.val.take len.val = (a.val.take len.val).map (Option.map (relabel ack sw w)) := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take, List.getElem?_map, List.getElem?_take]
    by_cases hj : j < len.val
    · simp only [hj, ↓reduceIte, h j, Nat.zero_le, true_and]
    · simp only [hj, ↓reduceIte, Option.map_none]
  refine ⟨?_, ?_⟩
  · unfold taken
    rw [htake, filterMap_map_option]
  · apply List.ext_getElem?
    intro j
    rw [List.getElem?_drop, List.getElem?_drop, h]
    have : ¬ (0 ≤ len.val + j ∧ len.val + j < len.val) := by omega
    simp only [this, ↓reduceIte]

/-- A relabeled segment is the spec's released segment: the ACK is the
wire form of RCV.NXT, the window of a SYN is RCV.WND up to 65535, any other
the advertised window (`TcpSpec.released`). -/
theorem segment_relabel (view : B → Slice U8) (t : TcpSpec.Tcb) (ack : U32) (sw w : U64)
    (hack : seq ack = TcpSpec.wireSeq t.rcvNext) (hsw : sw.val = min 65535 t.rcvWindow)
    (hw : w.val = TcpSpec.advertised t) (x : types.Segment B) :
    TcpSpec.Effect.segment (segment view (relabel ack sw w x)) =
      (fun p : TcpSpec.Segment => TcpSpec.Effect.segment
        { p with header := { p.header with
          ack := TcpSpec.wireSeq t.rcvNext,
          window := UInt16.ofNat (if p.syn then min 65535 t.rcvWindow else TcpSpec.advertised t) } })
        (segment view x) := by
  have c16 : ∀ v : U64, v.val ≤ 65535 → half (UScalar.cast .U16 v) = UInt16.ofNat v.val := by
    intro v hv
    unfold half
    rw [UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hsw' : sw.val ≤ 65535 := by rw [hsw]; exact Nat.min_le_left _ _
  have hw' : w.val ≤ 65535 := by rw [hw]; exact Nat.min_le_left _ _
  simp only [segment, relabel, TcpSpec.Segment.syn, flags, hack]
  by_cases hs : x.flags.val.testBit 1 = true
  · simp only [hs, ↓reduceIte, c16 sw hsw', hsw]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, c16 w hw', hw]

/-- RFC 9293 section 3.10.7.4 and RFC 1122 section 4.2.3.2: from the
relation in the middle of an event with nothing released yet,
`hold_acks(false)` is the spec's `holdAcks false`: the TCB has no batch
and no deferred segment, and the spec's released segments
(`TcpSpec.released t`) are the engine's, ahead of the staged effects `fx`.
On the engine side, the released slots are the deferred ones, each
rewritten by `relabel` with the wire form of RCV.NXT, RCV.WND up to 65535
and the advertised window. -/
theorem hold_release_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (quiet : s.releasing.val = 0) (scale : t.receiveScale ≤ 14) :
    ∃ s', rules.TcpConnection.hold_acks W.asRef W.asMut W.clone W.services s false = ok s' ∧
      Mid W s' a { t with batchPending := false, deferredSegments := [] } (TcpSpec.released t) fx ∧
      ∃ ack sw w, seq ack = TcpSpec.wireSeq t.rcvNext ∧ sw.val = min 65535 t.rcvWindow ∧
        w.val = TcpSpec.advertised t ∧
        taken s'.deferred s'.releasing = (taken s.deferred s.deferred_len).map (relabel ack sw w) := by
  have b := mid.body
  obtain ⟨ack, hack, hseq⟩ := wire_rpos s.tcb.rcv_next t.rcvNext b.tcb.rcvNext
  obtain ⟨sw, hsw, hswv⟩ := TableProofs.ok_of_spec (min64_spec 65535#u64 s.tcb.rcv_window)
  obtain ⟨w, hw, hwv⟩ := advertised_spec b.tcb scale
  obtain ⟨a', ha', hj⟩ := hold_acks_loop1_spec s.deferred_len ack sw w b.deferredLen _
    s.deferred 0#usize rfl (Nat.zero_le _)
  have hj0 : ∀ j, a'.val[j]? = if 0 ≤ j ∧ j < s.deferred_len.val then
      (s.deferred.val[j]?).map (Option.map (relabel ack sw w)) else s.deferred.val[j]? := hj
  obtain ⟨htaken, -⟩ := taken_relabel s.deferred a' s.deferred_len ack sw w hj0
  have hd : t.deferredSegments = (taken s.deferred s.deferred_len).map (segment W.view) := by
    have h := b.deferred
    simp only [quiet, ↓reduceIte] at h
    exact h
  have htake : a'.val.take s.deferred_len.val =
      (s.deferred.val.take s.deferred_len.val).map (Option.map (relabel ack sw w)) := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take, List.getElem?_map, List.getElem?_take]
    by_cases hjl : j < s.deferred_len.val
    · simp only [hjl, ↓reduceIte, hj0 j, Nat.zero_le, true_and]
    · simp only [hjl, ↓reduceIte, Option.map_none]
  have hsw2 : sw.val = min 65535 t.rcvWindow := by rw [hswv, b.tcb.rcvWindow]; rfl
  have full : ∀ o ∈ a'.val.take s.deferred_len.val, o.isSome := by
    intro o ho
    rw [htake] at ho
    obtain ⟨o0, h0, rfl⟩ := List.mem_map.mp ho
    have := b.deferredFull quiet o0 h0
    cases o0 <;> simp_all
  refine ⟨{ s with tcb := { s.tcb with batch_pending := false }, deferred := a', releasing := s.deferred_len },
      ?_, ?_, ack, sw, w, hseq, hsw2, hwv, htaken⟩
  · unfold rules.TcpConnection.hold_acks
    simp only [Bool.false_eq_true, ↓reduceIte, hack, bind_ok, hsw, hw, ha']
  have w0 := b.window
  have q := b.board
  exact
    { body :=
        { tcb := { b.tcb with batchPending := rfl }
          window := ⟨w0.shape, w0.runs, w0.next, w0.ready, w0.held⟩
          send := by
            obtain ⟨base, text, rv, sv, hu, hu2, htext, c⟩ := b.send
            exact ⟨base, text, rv, sv, hu, hu2, htext, ⟨c.cursor, c.packed, c.fin, c.quiet⟩⟩
          gather := b.gather
          board := ⟨q.words, q.span, q.una, q.marked, q.clear, q.count⟩
          deferredLen := b.deferredLen
          deferredFull := fun _ => full
          deferred := by
            by_cases h0 : s.deferred_len.val = 0
            · simp [h0, taken]
            · simp [h0]
          deferredExact := by
            intro p hp
            change p ∈ taken a' s.deferred_len at hp
            rw [htaken] at hp
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            exact b.deferredExact q hq
          retained := b.retained
          retainedExact := b.retainedExact
          retainedFormed := b.retainedFormed
          options := b.options
          sentCapacity := b.sentCapacity
          recvFits := b.recvFits
          sackFits := b.sackFits
          clock := b.clock }
      outlets := ⟨mid.outlets.ip, mid.outlets.user⟩
      frame := ⟨mid.frame.pair, mid.frame.ipCapacity, mid.frame.userCapacity,
        mid.frame.batchReserve, mid.frame.choice, mid.frame.serves,
        mid.frame.recv, mid.frame.deferFits⟩
      staged := mid.staged
      releasing := Or.inr ⟨rfl, full⟩
      released := by
        show TcpSpec.released t = (taken a' s.deferred_len).map _
        rw [htaken, TcpSpec.released, hd, List.map_map, List.map_map]
        apply List.map_congr_left
        intro x _
        exact (segment_relabel W.view t ack sw w hseq hsw2 hwv x).symm
      owed := mid.owed }

/-- The `finishBatch` event's core (`TcpSpec.stepCore t c .finishBatch`),
from the start of an event: the translated `finish_batch` gives the
relation with the spec's TCB after the event, its released segments
(`TcpSpec.releasedBy`), nothing staged, and no refresh. The engine's
released slots are its deferred ones rewritten by `relabel`, as in
`hold_release_mid`. -/
theorem finish_batch_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (quiet : s.releasing.val = 0) (scale : t.receiveScale ≤ 14) :
    ∃ s', rules.TcpConnection.finish_batch W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.stepCore t c .finishBatch).1 (TcpSpec.releasedBy t c .finishBatch) [] ∧
      (TcpSpec.stepCore t c .finishBatch).2.1 = TcpSpec.releasedBy t c .finishBatch ++ [] ∧
      (TcpSpec.stepCore t c .finishBatch).2.2 = false ∧
      ∃ ack sw w, seq ack = TcpSpec.wireSeq t.rcvNext ∧ sw.val = min 65535 t.rcvWindow ∧
        w.val = TcpSpec.advertised t ∧
        taken s'.deferred s'.releasing = (taken s.deferred s.deferred_len).map (relabel ack sw w) := by
  obtain ⟨s', h, m, rest⟩ := hold_release_mid W mid quiet scale
  exact ⟨s', by unfold rules.TcpConnection.finish_batch; exact h, m, by simp [TcpSpec.stepCore,
    TcpSpec.releasedBy, TcpSpec.holdAcks_false], rfl, rest⟩

#print axioms hold_acks_loop1_spec
#print axioms hold_release_mid
#print axioms finish_batch_core

end TcpEngineRefines
