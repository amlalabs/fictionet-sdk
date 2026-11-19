import Http2EngineTable
import Http2EngineWire

/-! # The translated sweep is the spec's `sweep`

`Http2::sweep` (engines/http2/src) against `Interface.sweep`
(`Http2EngineSpec.lean`): from any state the relation holds in, the
translated sweep returns, and the relation holds between its result and the
spec's sweep of the spec state. Every accepted step of the engine ends with
it, as every accepted spec step does (`advance`).
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineTable
open Http2Spec Http2Spec.Interface

namespace Http2EngineSweep

/-- What the engine's sweep reads of the connection (`Sweep`). -/
def sweepOf (x : Conn B) : fictionet_engine_http2.Sweep :=
  { local_high := x.local_high, remote_high := x.remote_high, now := x.now, rtt := x.rtt,
    settings_acked := x.settings_acked, transport_closed := x.transport_closed,
    failed := x.failure.isSome }

/-- All work has drained and no field block is open. -/
def drained (x : Conn B) : Bool :=
  decide (x.wire.len.val = 0) && decide (x.events.len.val = 0) && decide (x.blocks.len.val = 0) &&
    decide (x.fragments.frames.val = 0) && x.block.isNone

/-! ## Finding slots -/

theorem find_filter (t : Table) (L : List Usize) (p : Usize → Bool) (k : Nat)
    (hd : L.Pairwise (fun r s => idOf t r < idOf t s)) :
    (L.filter p).find? (fun s => idOf t s = k) = (L.find? (fun s => idOf t s = k)).filter p := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
    have hrs := List.pairwise_cons.mp hd
    have ih := ih hrs.2
    by_cases hp : p r = true
    · rw [List.filter_cons_of_pos hp]
      by_cases hk : idOf t r = k
      · simp [hk, hp, Option.filter]
      · simp [hk, ih]
    · rw [List.filter_cons_of_neg hp]
      by_cases hk : idOf t r = k
      · have hnone : rs.find? (fun s => idOf t s = k) = none := by
          rw [List.find?_eq_none]
          intro s hs
          have := hrs.1 s hs
          simp; omega
        rw [ih, hnone]
        simp [hk, hp, Option.filter]
      · simp [hk, ih]

theorem slotOf_some (t : Table) (k : Nat) (s : Usize) (h : slotOf t k = some s) :
    s ∈ order t ∧ idOf t s = k := by
  unfold slotOf at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-! ## The spec's retirement test through the relation -/

theorem isEmpty_noticesOf (es : List fictionet_engine_http2.Event) (os fs is) :
    (noticesOf es os fs is).isEmpty = es.isEmpty := by
  cases es <;> simp [noticesOf]

theorem local_eq (h : Represents bytes x a) (k : Nat) :
    Local a.engine k = localOf x.streams.server k := by
  unfold Local localOf
  rw [h.role, h.server]
  cases x.role <;> simp only [Http2EngineView.role] <;> (rw [Bool.eq_iff_iff]; simp)

theorem reorder (p w e b f n z : Bool) :
    (p && w && e && b && f && n && z) = (w && e && b && f && n && (p && z)) := by
  cases p <;> cases w <;> cases e <;> cases b <;> cases f <;> cases n <;> cases z <;> rfl

/-- The spec's `retirable` is the engine's test on the stored slot, once all
work has drained; an identifier with no stored record never retires. -/
theorem retirable_eq (bytes : B → List UInt8) (h : Represents bytes x a) (k : Nat) :
    retirable a k = (drained x && (slotOf x.streams k).any (retirableS x.streams (sweepOf x))) := by
  obtain ⟨⟨m, hm, -⟩, hrec⟩ := h.records
  obtain ⟨⟨cm, hcm, -⟩, hcon⟩ := h.content
  have hk := hrec k
  cases hs : slotOf x.streams k with
  | none =>
    simp only [hs, Option.map_none, Option.getD_none] at hk
    simp [retirable, hk]
  | some s =>
    obtain ⟨hmem, hid⟩ := slotOf_some _ _ _ hs
    have hlt : s.val < x.streams.order.val.length := by
      apply List.mem_range.mp
      apply h.slots.partition.mem_iff.mp
      exact List.mem_map.mpr ⟨s, List.mem_append_left _ hmem, rfl⟩
    have hrlt : s.val < x.streams.records.val.length := by rw [h.slots.records]; exact hlt
    obtain ⟨r, hr⟩ : ∃ r, x.streams.records.val[s.val]? = some r :=
      ⟨_, List.getElem?_eq_getElem hrlt⟩
    simp only [hs, Option.map_some, Option.getD_some, recordOf, hr] at hk
    have hck := hcon k
    simp only [hs, Option.map_some, Option.getD_some] at hck
    have hlen : (octetsOf x.arena (heldOf x.streams s)).length = (heldOf x.streams s).len.val :=
      octetsOf_length _ _ h.arena _ (List.mem_map.mpr ⟨s, hmem, rfl⟩)
    have hcontent : (a.content k).isEmpty = decide ((heldOf x.streams s).len.val = 0) := by
      rw [hck]
      cases e : octetsOf x.arena (heldOf x.streams s) with
      | nil => rw [e] at hlen; simp at hlen ⊢; omega
      | cons b bs => rw [e] at hlen; simp at hlen ⊢; omega
    obtain ⟨ws, wos, wfs, hw, -, -, haw, -⟩ := h.wire
    obtain ⟨es, os, fs, is, he, -, -, -, hae, -⟩ := h.events
    obtain ⟨bs, hb, hab⟩ := h.processFields
    have hwire : a.wire.isEmpty = decide (x.wire.len.val = 0) := by
      rw [haw, Http2EngineWire.isEmpty_transmissionsOf, hw.len]; cases ws <;> simp
    have hev : a.events.isEmpty = decide (x.events.len.val = 0) := by
      rw [hae, isEmpty_noticesOf, he.len]; cases es <;> simp
    have hpf : a.processFields.isEmpty = decide (x.blocks.len.val = 0) := by
      have := congrArg List.isEmpty hab
      simp only [List.isEmpty_map] at this
      rw [this, hb.len]; cases bs <;> simp
    have hfr : (a.fragments.frames == 0) = decide (x.fragments.frames.val = 0) := by
      rw [h.fragments.1]; by_cases e : x.fragments.frames.val = 0 <;> simp [fragmentsOf, e]
    have hblock : a.engine.block.isNone = x.block.isNone := by
      rw [h.block]; cases x.block <;> rfl
    have hloc := local_eq h k
    simp only [retirable, Seen]
    rw [hk, hwire, hev, hpf, hfr, hblock, hcontent, hloc, h.localHigh, h.remoteHigh,
      h.transportClosed, h.failure, h.settingsAcked, h.now, h.rtt]
    unfold drained retirableS sweepOf
    simp only [hr, Option.any_some, hid]
    have e3 : ((stream r).state != State.idle) = !idleS r.state := by
      simp only [stream]; cases r.state <;> rfl
    have e5 : (RfcState (stream r).state == State.closed) = closedS r.state := by
      simp only [stream]; cases r.state <;> rfl
    have e8 : Option.all (fun sent => decide (sent + x.rtt.val < x.now.val)) (stream r).resetAt =
        quietS r (sweepOf x) := by
      simp only [stream, Http2EngineView.optional, quietS, sweepOf]
      cases r.has_reset_at
      · rfl
      · show decide (r.reset_at.val + x.rtt.val < x.now.val) = (decide (r.reset_at.val < x.now.val) && decide (x.rtt.val < x.now.val - r.reset_at.val))
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true]; omega
    have ef : (Option.map code x.failure).isSome = x.failure.isSome := by
      cases x.failure <;> rfl
    have eF : (stream r).failed = r.failed := rfl
    have eC : (stream r).closedDelivered = r.closed_delivered := rfl
    rw [e3, e5, e8, ef, eF, eC]
    by_cases hi : idleS r.state = true
    · simp [hi]
    · have e6 : ((stream r).peerSaw || (stream r).state == State.idle ||
          decide ((stream r).closedAt < x.settings_acked.val)) =
          (r.peer_saw || decide (r.closed_at.val < x.settings_acked.val)) := by
        simp only [stream]
        have : (state r.state == State.idle) = false := by
          cases hs : r.state <;> simp_all [idleS, state]
        rw [this, Bool.or_false]; rfl
      rw [e6]
      simp only [sweepOf, Bool.or_assoc]
      exact reorder _ _ _ _ _ _ _


/-! ## The sweep -/

theorem heldSum_split (t : Table) (L : List Usize) (p : Usize → Bool) :
    heldSum t L = heldSum t (L.filter p) + heldSum t (L.filter (fun s => !p s)) := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    unfold heldSum at ih ⊢
    by_cases hp : p s = true
    · simp [hp, ih]; omega
    · simp [hp, ih]; omega

theorem usize_zero (u : Usize) : decide (u = 0#usize) = decide (u.val = 0) := by
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (by simpa using e)⟩

/-- The content a kept slot holds is the same after the sweep. -/
theorem octets_kept {t t' : Table} {A A' : Chunks} {sw : fictionet_engine_http2.Sweep} {freed : U64}
    (hsw : Swept t A sw freed t' A') (s : Usize) (hs : s ∈ order t') :
    octetsOf A' (heldOf t' s) = octetsOf A (heldOf t s) := by
  unfold octetsOf
  rw [hsw.chains s hs, hsw.held s hs, hsw.bytes]

/-- After the sweep, the slot stored for `k` is the one before, unless it
retired. -/
theorem slotOf_swept {t t' : Table} {A A' : Chunks} {sw : fictionet_engine_http2.Sweep} {freed : U64}
    (hs : Slots t) (hsw : Swept t A sw freed t' A') (k : Nat) :
    slotOf t' k = (slotOf t k).filter (fun s => !retirableS t sw s) := by
  have hid : ∀ s, idOf t' s = idOf t s := fun s => by simp [idOf, hsw.ids]
  unfold slotOf
  rw [hsw.kept]
  simp only [hid]
  exact find_filter t _ _ k hs.sorted

theorem lookup_failed (c : Connection) (k : Nat) : (Lookup c k).failed = (c.streams k).failed := by
  simp only [Lookup]; split <;> split <;> rfl

theorem sweep_failedEmpty (a : Interface.State)
    (h : ∀ k, (Lookup a.engine k).failed = true → a.content k = []) :
    ∀ k, (Lookup (sweep a).engine k).failed = true → (sweep a).content k = [] := by
  intro k hf
  rw [lookup_failed, sweep_stream] at hf
  rw [sweep_content]
  by_cases hr : retirable a k = true
  · simp [hr]
  · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    exact h k (by rw [lookup_failed]; exact hf)

/-- The translated sweep refines the spec's: from any state the relation
holds in, it returns, and its result is related to the spec's sweep. -/
theorem represents_sweep (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    ∃ x', fictionet_engine_http2.Http2.sweep x = ok x' ∧ Represents bytes x' (sweep a) := by
  have hret := retirable_eq bytes h
  obtain ⟨⟨m, hm, -⟩, hrec⟩ := h.records
  obtain ⟨⟨cm, hcm, -⟩, hcon⟩ := h.content
  have hfin1 : FiniteNormal (sweep a).engine.streams := by
    simp only [sweep, hm]; exact FiniteNormal.change ⟨m, rfl⟩ _
  have hfin2 : FiniteNormal (sweep a).content := by
    simp only [sweep, hcm]; exact FiniteNormal.change ⟨cm, rfl⟩ _
  unfold fictionet_engine_http2.Http2.sweep
  simp only [fictionet_engine_http2.ring.Ring.impl.len, bind_ok, core.option.Option.is_none,
    usize_zero]
  by_cases hd : drained x = true
  · have hd' : (decide (x.wire.len.val = 0) && decide (x.events.len.val = 0) &&
        decide (x.blocks.len.val = 0) && decide (x.fragments.frames.val = 0) && x.block.isNone) =
        true := hd
    simp only [hd', ↓reduceIte]
    have hsum : heldSum x.streams (order x.streams) ≤ U64.max := by
      have := h.contentBytes; unfold heldSum; rw [← this]; scalar_tac
    obtain ⟨freed, t', A', hrun, hsw⟩ :=
      sweep_spec x.streams x.arena (sweepOf x) h.slots h.counted h.arena hsum
    have hsplit := heldSum_split x.streams (order x.streams) (retirableS x.streams (sweepOf x))
    have hcb : x.content_bytes.val = heldSum x.streams (order x.streams) := h.contentBytes
    obtain ⟨cb, hcbr, hcbv⟩ := ok_of_spec (U64.sub_spec (x := x.content_bytes) (y := freed)
      (by rw [hsw.freed, hcb]; omega))
    have hrun' : fictionet_engine_http2.streams.Streams.sweep x.streams x.arena
        { local_high := x.local_high, remote_high := x.remote_high, now := x.now, rtt := x.rtt,
          settings_acked := x.settings_acked, transport_closed := x.transport_closed,
          failed := x.failure.isSome } = ok (freed, t', A') := hrun
    refine ⟨{ x with content_bytes := cb, streams := t', arena := A' }, by simp [hrun', hcbr], ?_⟩
    have hkeptMem : ∀ s ∈ order t', s ∈ order x.streams := by
      intro s hs; rw [hsw.kept] at hs; exact List.mem_of_mem_filter hs
    have hidS : ∀ s, idOf t' s = idOf x.streams s := fun s => by simp [idOf, hsw.ids]
    have hrecS : ∀ s, recordOf t' s = recordOf x.streams s := fun s => by simp [recordOf, hsw.records]
    exact { h with
      slots := hsw.slots
      counted := hsw.counted
      server := by rw [hsw.server]; exact h.server
      records := ⟨hfin1, fun k => by
        rw [sweep_stream, hret, hd, Bool.true_and, slotOf_swept h.slots hsw]
        have hk := hrec k
        cases hs : slotOf x.streams k with
        | none => simp only [hs, Option.any_none, Bool.false_eq_true, ↓reduceIte] at hk ⊢; simpa using hk
        | some s =>
          simp only [hs, Option.any_some, Option.map_some, Option.getD_some] at hk ⊢
          by_cases hq : retirableS x.streams (sweepOf x) s = true
          · simp [hq, Option.filter]
          · simp [hk, Option.filter, hq, hrecS]⟩
      nondefault := fun s hs => by rw [hrecS]; exact h.nondefault s (hkeptMem s hs)
      named := fun s hs => by
        simp only [hidS, hsw.server]; exact h.named s (hkeptMem s hs)
      tableRoom := by rw [hsw.orderLen]; exact h.tableRoom
      content := ⟨hfin2, fun k => by
        rw [sweep_content, hret, hd, Bool.true_and, slotOf_swept h.slots hsw]
        have hk := hcon k
        cases hs : slotOf x.streams k with
        | none => simp only [hs, Option.any_none, Bool.false_eq_true, ↓reduceIte] at hk ⊢; simpa using hk
        | some s =>
          simp only [hs, Option.any_some, Option.map_some, Option.getD_some] at hk ⊢
          by_cases hq : retirableS x.streams (sweepOf x) s = true
          · simp [hq, Option.filter]
          · have hs' : s ∈ order t' := by
              rw [hsw.kept]
              exact List.mem_filter.mpr ⟨(slotOf_some _ _ _ hs).1, by simpa using hq⟩
            simp [hk, Option.filter, hq, octets_kept hsw s hs']⟩
      arena := hsw.arena
      failedEmpty := sweep_failedEmpty a h.failedEmpty
      contentBytes := by
        show cb.val = _
        rw [hcbv.1, hcb, hsw.freed]
        have : ((order t').map (fun s => (heldOf t' s).len.val)).sum =
            heldSum x.streams ((order x.streams).filter (fun s => !retirableS x.streams (sweepOf x) s)) := by
          unfold heldSum
          rw [← hsw.kept]
          congr 1
          exact List.map_congr_left (fun s hs => by rw [hsw.held s hs])
        rw [this]
        omega }
  · have hd' : (decide (x.wire.len.val = 0) && decide (x.events.len.val = 0) &&
        decide (x.blocks.len.val = 0) && decide (x.fragments.frames.val = 0) && x.block.isNone) =
        false := by rw [Bool.eq_false_iff]; exact hd
    simp only [hd', Bool.false_eq_true, ↓reduceIte]
    refine ⟨x, rfl, ?_⟩
    have hdf : drained x = false := by simpa using hd
    exact { h with
      records := ⟨hfin1, fun k => by rw [sweep_stream, hret, hdf]; simpa using hrec k⟩
      content := ⟨hfin2, fun k => by rw [sweep_content, hret, hdf]; simpa using hcon k⟩
      failedEmpty := sweep_failedEmpty a h.failedEmpty }

end Http2EngineSweep
