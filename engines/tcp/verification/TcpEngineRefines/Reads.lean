import TcpEngineRefines.Sources
import Stack

/-! # The parts of `Machines.Refines` that read the engine or pull an output

Round 3A of the TCP completion plan (step 4). Each theorem is one field of
core's `Machines.Refines (layer W) (machine W start) (RelOver W)`, stated
for the translated trait instance of `TcpConnection` (lib.rs) and the machine
`machine W start` (`TcpSpec.shell` over the Rust items), with no premise
but the relation:

- `holds_up`, `holds_down` (`HoldsRefines`): the translated `holds` answers
  whether the machine's outlet holds an item (RFC 9293 section 3.9.1.3 for
  the application's results, section 3.9.2 for the requests to IP);
- `up`, `down` (`SourceRefines`): a translated pull is the machine's give of
  its queue's head, from `up_rel` and `down_rel` (Sources.lean); `ready`
  and `skip` are core's defaults, which show nothing;
- `room_below_spec`, `room_above_spec` (`RoomRefines`): the translated
  `room` answers the machine's `roomBelow` and `roomAbove` (decision 3:
  not spent, no batch pending for commands, and room for the step's polls
  and its input), through `spent_spec` (`Tcb::spent` is `Engine.Spent`) and
  `free_spec` (`free` is `Engine.Free`).

`free` sums its counts in `u128` (lib.rs), so the answer is exact for every
queue size: `Rel` bounds neither the batch reserve nor the sizes, and a
`usize` sum of four counts could overflow.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The translated `holds` toward the application answers whether the
machine holds a result for it. -/
theorem holds_up (W : World B S) (start : TcpSpec.Shell) :
    Machines.HoldsRefines
      (TcpConnection.Insts.Fictionet_coreHoldsUpNotice SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
        DEFER W.asRef W.asMut W.clone W.services)
      (machine W start).up (RelOver W) := by
  intro s a rel
  obtain ⟨xs, held, queue⟩ := rel.outlets.user
  refine ⟨!decide (xs = []), ?_, ?_⟩
  · show TcpConnection.Insts.Fictionet_coreHoldsUpNotice.holds W.asRef W.asMut W.clone W.services s = _
    unfold TcpConnection.Insts.Fictionet_coreHoldsUpNotice.holds
    rw [QueueProofs.is_empty_spec s.user xs held]
    simp only [bind_ok]; cases decide (xs = []) <;> rfl
  · show (!decide (xs = [])) = true ↔ a.1.engine.userQueue ≠ []
    rw [queue]
    cases xs <;> simp

/-- The translated `holds` toward IP answers whether the machine holds a
request for IP. -/
theorem holds_down (W : World B S) (start : TcpSpec.Shell) :
    Machines.HoldsRefines
      (TcpConnection.Insts.Fictionet_coreHoldsDownIpOutput SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
        DEFER W.asRef W.asMut W.clone W.services)
      (machine W start).down (RelOver W) := by
  intro s a rel
  obtain ⟨xs, held, queue⟩ := rel.outlets.ip
  refine ⟨!decide (xs = []), ?_, ?_⟩
  · show TcpConnection.Insts.Fictionet_coreHoldsDownIpOutput.holds W.asRef W.asMut W.clone W.services s = _
    unfold TcpConnection.Insts.Fictionet_coreHoldsDownIpOutput.holds
    rw [QueueProofs.is_empty_spec s.ip xs held]
    simp only [bind_ok]; cases decide (xs = []) <;> rfl
  · show (!decide (xs = [])) = true ↔ a.1.engine.ipQueue ≠ []
    rw [queue]
    cases xs <;> simp

/-- A translated pull of the application's results is the machine's give
of its queue's head, and keeps `RelOver`. -/
theorem up (W : World B S) (start : TcpSpec.Shell) :
    Machines.SourceRefines
      (TcpConnection.Insts.Fictionet_coreSourceUpNotice SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
        DEFER W.asRef W.asMut W.clone W.services)
      (machine W start).up (RelOver W) := by
  refine ⟨?_, Machines.ready_default rfl rfl⟩
  intro s a rel
  obtain ⟨o, s', next, -, a', give, rel'⟩ := up_rel W s a.1 rel
  exact ⟨o, s', (a', { a.2 with up := a.2.up ++ o.toList }), next, ⟨give, rfl⟩, rel'⟩

/-- A translated pull of the requests for IP is the machine's give of its
queue's head, and keeps `RelOver`. -/
theorem down (W : World B S) (start : TcpSpec.Shell) :
    Machines.SourceRefines
      (TcpConnection.Insts.Fictionet_coreSourceDownIpOutput SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
        DEFER W.asRef W.asMut W.clone W.services)
      (machine W start).down (RelOver W) := by
  refine ⟨?_, Machines.ready_default rfl rfl⟩
  intro s a rel
  obtain ⟨o, s', next, -, a', give, rel'⟩ := down_rel W s a.1 rel
  exact ⟨o, s', (a', { a.2 with down := a.2.down ++ o.toList }), next, ⟨give, rfl⟩, rel'⟩

#print axioms holds_up
#print axioms holds_down
#print axioms up
#print axioms down

/-! ## Room

`Tcb::spent` is `Engine.Spent` and `free` is `Engine.Free`, so the two
translated `room`s answer the machine's `roomBelow` and `roomAbove`
exactly, in both directions. -/

theorem filterMap_id_length {α : Type} :
    ∀ l : List (Option α), (∀ o ∈ l, o.isSome) → (l.filterMap id).length = l.length
  | [], _ => rfl
  | none :: _, h => absurd (h none List.mem_cons_self) (by simp)
  | some x :: l, h => by
    have ih := filterMap_id_length l (fun o ho => h o (List.mem_cons_of_mem _ ho))
    simp only [List.filterMap_cons, id, List.length_cons]
    exact congrArg (· + 1) ih

/-- The deferred segments the engine holds are `deferred_len` many. -/
theorem taken_length {α : Type} {N : Usize} (a : Array (Option α) N) (len : Usize)
    (le : len.val ≤ N.val) (full : ∀ o ∈ a.val.take len.val, o.isSome) :
    (taken a len).length = len.val := by
  unfold taken
  rw [filterMap_id_length _ full, List.length_take, a.property]
  exact Nat.min_eq_left le

theorem horizon_spec : control.HORIZON ⦃ h => h.val = TcpSpec.horizon ⦄ := by
  unfold control.HORIZON control.LIMIT control.CYCLE
  step* by scalar_tac
  all_goals simp_all [TcpSpec.horizon, U64.size, U64.numBits]

/-- `SentRing::front` is the first of the ring's entries. -/
theorem front_spec {SENT : Usize} (q : send.SentRing SENT) (hh : q.head.val < SENT.val) :
    send.SentRing.front q = ok (ringEntries q).head? := by
  unfold send.SentRing.front
  have len := q.entries.property
  by_cases h : q.len.val = 0
  · have : ¬ q.len > 0#usize := by scalar_tac
    simp only [this, ↓reduceIte, ringEntries]
    rw [h, List.take_zero]
    rfl
  · have : q.len > 0#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    have hi : q.head.val < q.entries.length := by simp [len, hh]
    obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries q.head hi)
    simp only [hv, bind_ok, ringEntries]
    simp only [List.head?_take, h, ↓reduceIte]
    rw [List.head?_rotate (by rw [len]; omega), hvv]
    simp

/-- `Tcb::spent` is `Engine.WordsSpent` of the related spec engine: the TCB's
words `Engine.Spent` tests. -/
theorem spent_spec (t : control.Tcb) (e : TcpSpec.Engine) (r : TcbRel t e.tcb) :
    control.Tcb.spent t ⦃ b => (b = true ↔ e.WordsSpent) ⦄ := by
  have hn := r.sndNext
  have hr := r.rcvNext
  have hd := r.delivered
  have hp := r.probeInterval
  -- The interval is stored up to `far`, above `horizon / 2` (audit D8).
  rw [show far = 2 ^ 63 from rfl] at hp
  have hc : (cong t.congestion).cwnd = e.tcb.congestion.cwnd := by rw [r.congestion]
  have hu : (cong t.congestion).duplicateAcks = e.tcb.congestion.duplicateAcks := by
    rw [r.congestion]
  have hb : (cong t.congestion).bytesAcked = e.tcb.congestion.bytesAcked := by
    rw [r.congestion]
  have hs : (cong t.congestion).ssthresh = e.tcb.congestion.ssthresh := by
    rw [r.congestion]
  have hl : (cong t.congestion).limitedSent = e.tcb.congestion.limitedSent := by
    rw [r.congestion]
  simp only [cong] at hc hu hb hs hl
  simp only [spos, rpos] at hn hr
  obtain ⟨h, eh, hv⟩ := TableProofs.ok_of_spec horizon_spec
  unfold control.Tcb.spent
  simp only [eh, bind_ok]
  unfold control.CYCLE
  simp only [TcpSpec.horizon] at hv
  step* by (simp only [U64.size, U64.numBits] at i1_post; omega)
  have c : i1.val = 2 ^ 32 := by simpa [U64.size, U64.numBits] using i1_post
  simp only [TcpSpec.Engine.WordsSpent, TcpSpec.horizon, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> intro x <;> scalar_tac

/-- `TcpConnection::spent` is `Engine.Spent` of the related spec engine: the TCB's
words (`spent_spec`), or the head entry's transmission count, which the
relation holds exactly (`SentRel.transmissions`). -/
theorem tcp_spent_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (e : TcpSpec.Engine)
    (body : Body W s e.tcb) :
    ∃ b, TcpConnection.spent W.asRef W.asMut W.clone W.services s = ok b ∧ (b = true ↔ e.Spent) := by
  obtain ⟨w, hw, hwv⟩ := TableProofs.ok_of_spec (spent_spec s.tcb e body.tcb)
  obtain ⟨base, text, -, sv, -⟩ := body.send
  obtain ⟨h, eh, hv⟩ := TableProofs.ok_of_spec horizon_spec
  have ec : control.CYCLE = ok 4294967296#u64 := by unfold control.CYCLE; rfl
  have cv : (4294967296#u64 : U64).val = 2 ^ 32 := rfl
  have hrel := sv.entries
  rw [TcpSpec.Engine.spent_iff, ← hwv]
  unfold TcpConnection.spent
  rw [front_spec s.sent sv.head, bind_ok]
  cases hq : ringEntries s.sent with
  | nil =>
    rw [hq] at hrel
    have ho : e.tcb.outstanding = [] := List.forall₂_nil_left_iff.mp hrel
    simp only [List.head?_nil, bind_ok, hw]
    refine ⟨_, rfl, ?_⟩
    simp [TcpSpec.Engine.HeadSpent, ho]
  | cons x xs =>
    rw [hq] at hrel
    obtain ⟨y, ys, hxy, -, ho⟩ := List.forall₂_cons_left_iff.mp hrel
    have hhc : (4294967296#u64 : U64).val ≤ h.val := by
      rw [hv, cv]; simp only [TcpSpec.horizon]; omega
    obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := h) (y := 4294967296#u64) hhc)
    simp only [List.head?_cons, eh, ec, hd, bind_ok, hw]
    refine ⟨_, rfl, ?_⟩
    have ht : x.transmissions.val = y.transmissions := hxy.transmissions
    have hge : x.transmissions ≥ d ↔ TcpSpec.horizon - 2 ^ 32 ≤ y.transmissions := by
      show d.val ≤ x.transmissions.val ↔ _
      rw [hdv.1, hv, cv, ht]
    simp only [TcpSpec.Engine.HeadSpent, ho, List.head?_cons, Option.any_some,
      decide_eq_true_eq, Bool.or_eq_true]
    rw [hge]

/-- `refresh_cached` stores `TcpConnection::spent` and changes nothing else: the
stored value answers `Engine.Spent` of any spec engine whose TCB the
engine's state is (`tcp_spent_spec`). -/
theorem refresh_cached_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (e : TcpSpec.Engine)
    (body : Body W s e.tcb) :
    ∃ b, TcpConnection.refresh_cached W.asRef W.asMut W.clone W.services s =
        ok { s with spent_cached := b } ∧ (b = true ↔ e.Spent) := by
  obtain ⟨b, hb, hiff⟩ := tcp_spent_spec W s e body
  refine ⟨b, ?_, hiff⟩
  unfold TcpConnection.refresh_cached
  simp only [hb, bind_ok]

/-- A `usize` has 32 or 64 bits. -/
theorem usize_lt (x : Usize) : x.val < 2 ^ 64 := by
  have h : x.val < 2 ^ UScalarTy.Usize.numBits := x.bv.isLt
  have e : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
  rcases System.Platform.numBits_eq with hn | hn <;> rw [e, hn] at h <;> omega

/-- `free` is `Engine.Free` of the related machine state. -/
theorem free_spec (W : World B S) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell) (rel : Rel W s a) (n m : Usize) :
    TcpConnection.free W.asRef W.asMut W.clone W.services s n m ⦃ r => (r = true ↔ a.engine.Free n.val m.val) ⦄ := by
  obtain ⟨xs, hx, qx⟩ := rel.outlets.ip
  obtain ⟨ys, hy, qy⟩ := rel.outlets.user
  have dl := taken_length s.deferred s.deferred_len rel.body.deferredLen (rel.body.deferredFull rel.idle.2)
  have hd := congrArg List.length rel.deferred
  rw [List.length_map, dl] at hd
  have hb := rel.frame.batchReserve
  have hic := rel.frame.ipCapacity
  have huc := rel.frame.userCapacity
  have lx := hx.1
  have ly := hy.1
  have qxl := congrArg List.length qx
  have qyl := congrArg List.length qy
  rw [List.length_map] at qxl qyl
  have c : ∀ x : Usize, (UScalar.cast .U128 x).val = x.val := fun x => by
    rw [UScalar.cast_val_eq]
    have := usize_lt x
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  have u1 := usize_lt s.ip.len
  have u2 := usize_lt s.deferred_len
  have u3 := usize_lt s.batch_reserve
  have u4 := usize_lt n
  have u5 := usize_lt s.user.len
  have u6 := usize_lt m
  unfold TcpConnection.free fictionet_core.queue.Queue.impl.len
  step*
  simp only [TcpSpec.Engine.Free, Bool.and_eq_true, decide_eq_true_eq]
  have cI := c IPQ
  have cU := c USERQ
  constructor <;> intro x <;> scalar_tac

theorem ip_room_spec : IP_ROOM ⦃ r => r.val = 24 ⦄ := by
  unfold IP_ROOM
  simp only [POLLS, IP_WORK, IP_RESERVE]
  step*

theorem user_room_spec : USER_ROOM ⦃ r => r.val = 24 ⦄ := by
  unfold USER_ROOM
  simp only [POLLS, USER_WORK, USER_RESERVE]
  step*

/-- `output_room` is room for the step's polls and its input
(`Engine.Room engineReserve`). -/
theorem output_room_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (rel : Rel W s a) :
    TcpConnection.output_room W.asRef W.asMut W.clone W.services s ⦃ r =>
      (r = true ↔ a.engine.Room TcpSpec.engineReserve) ⦄ := by
  obtain ⟨i, hi, iv⟩ := TableProofs.ok_of_spec ip_room_spec
  obtain ⟨u, hu, uv⟩ := TableProofs.ok_of_spec user_room_spec
  obtain ⟨r, hr, rv⟩ := TableProofs.ok_of_spec (free_spec W s a rel i u)
  unfold TcpConnection.output_room
  simp only [hi, hu, bind_ok, hr, WP.spec_ok]
  rw [rv, iv, uv]
  rfl

/-- The translated room for input from below answers the machine's
`roomBelow`: not spent, and room for the step's polls and its input. -/
theorem room_below_spec (W : World B S) (start : TcpSpec.Shell) :
    Machines.RoomRefines
      (TcpConnection.Insts.Fictionet_coreRoomUpBelow SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
        W.asRef W.asMut W.clone W.services)
      (machine W start).roomBelow (RelOver W) := by
  intro s a rel
  have hiff := rel.cached.spent
  obtain ⟨o, ho, hov⟩ := TableProofs.ok_of_spec (output_room_spec W s a.1 rel)
  refine ⟨(!s.spent_cached) && o, ?_, ?_⟩
  · show TcpConnection.room_below W.asRef W.asMut W.clone W.services s = _
    unfold TcpConnection.room_below
    simp only [ho, bind_ok]
    rfl
  · generalize s.spent_cached = b at hiff ⊢
    show ((!b) && o) = true ↔ ¬ a.1.engine.Spent ∧ a.1.engine.Room TcpSpec.engineReserve
    rw [← hiff, ← hov]
    cases b <;> cases o <;> simp

/-- The translated room for commands answers the machine's `roomAbove`: not
spent, no batch pending, and room for the step's polls and its input. -/
theorem room_above_spec (W : World B S) (start : TcpSpec.Shell) :
    Machines.RoomRefines
      (TcpConnection.Insts.Fictionet_coreRoomDownCommand SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
        DEFER W.asRef W.asMut W.clone W.services)
      (machine W start).roomAbove (RelOver W) := by
  intro s a rel
  have hiff := rel.cached.spent
  obtain ⟨o, ho, hov⟩ := TableProofs.ok_of_spec (output_room_spec W s a.1 rel)
  have bp := rel.body.tcb.batchPending
  refine ⟨((!s.spent_cached) && !s.tcb.batch_pending) && o, ?_, ?_⟩
  · show TcpConnection.room_above W.asRef W.asMut W.clone W.services s = _
    unfold TcpConnection.room_above
    simp only [ho, bind_ok]
    rfl
  · generalize s.spent_cached = b at hiff ⊢
    show (((!b) && !s.tcb.batch_pending) && o) = true ↔
      ¬ a.1.engine.Spent ∧ a.1.engine.tcb.batchPending = false ∧
        a.1.engine.Room TcpSpec.engineReserve
    rw [← hiff, ← hov, ← bp]
    cases b <;> cases o <;> cases s.tcb.batch_pending <;> simp

#print axioms spent_spec
#print axioms tcp_spent_spec
#print axioms refresh_cached_spec
#print axioms free_spec
#print axioms room_below_spec
#print axioms room_above_spec

end TcpEngineRefines
