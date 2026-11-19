import Http2EngineLocal
import Http2EngineStarts

/-! # PINGs of ours, and every Rust input

A PING the application sends (RFC 9113 section 6.7) is a local submission:
taken exactly when the connection can still send and the PING with its
eight octets fits the budgets (`ping_steps`, both sides). The engine reads
the opaque data as a 64-bit key the way the spec does (`pingKey`,
big-endian), remembers it with the streams closed now (`closedNow`), and
reuses the oldest of its `PingLimit` slots when all are taken (`Recent`).

`proved_steps`: every input the Rust engine takes, but `SendHeaders` (step 3.4), refines the spec's
`advance`, both sides, with no other hypothesis on the input.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineSteps Http2EngineFits Http2EngineLocal Http2EngineArena
  Http2EngineFail Http2EngineTable Http2EngineStep
open Http2Spec Http2Spec.Interface

namespace Http2EnginePing

variable {B : Type}

/-- Little-endian octets as a number. -/
def leNat : List Byte → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leNat l

theorem leNat_lt : ∀ l : List Byte, leNat l < 2 ^ (8 * l.length)
  | [] => by simp [leNat]
  | b :: l => by
    have ih := leNat_lt l
    have hb := b.isLt
    simp only [leNat, List.length_cons]
    rw [show 8 * (l.length + 1) = 8 + 8 * l.length by ring, Nat.pow_add]
    omega

/-- `BitVec.fromLEBytes` is the little-endian value of its octets. -/
theorem fromLEBytes_toNat : ∀ l : List Byte, (BitVec.fromLEBytes l).toNat = leNat l
  | [] => by simp [BitVec.fromLEBytes, leNat]
  | b :: l => by
    have ih := fromLEBytes_toNat l
    have hl := leNat_lt l
    have hb := b.isLt
    unfold BitVec.fromLEBytes
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ih]
    have hp : 0 < 2 ^ (8 * l.length) := Nat.two_pow_pos _
    have hN : 2 ^ (8 * (b :: l).length) = 2 ^ (8 * l.length) * 256 := by
      simp only [List.length_cons]; rw [show 8 * (l.length + 1) = 8 * l.length + 8 by ring, Nat.pow_add]
    have hbt : b.toNat < 256 := hb
    have h1 : leNat l % (2 ^ (8 * l.length) * 256) = leNat l := Nat.mod_eq_of_lt (by nlinarith)
    have h2 : b.toNat % (2 ^ (8 * l.length) * 256) = b.toNat := Nat.mod_eq_of_lt (by nlinarith)
    rw [hN, h1, h2, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by nlinarith), Nat.lor_comm, ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hbt), Nat.shiftLeft_eq]
    simp only [leNat]
    ring


/-- Big-endian folding is the little-endian value of the reversed octets. -/
theorem foldl_be (l : List U8) :
    l.foldl (fun acc b => acc * 256 + b.val) 0 = leNat (l.map U8.bv).reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, leNat]
    have hv : b.bv.toNat = b.val := rfl
    rw [hv]; ring

/-- RFC 9113 section 6.7: the engine's 64-bit key of a PING's opaque data
is the spec's `pingKey` of the same eight octets (big-endian). -/
theorem from_be_bytes_key (d : Array U8 8#usize) :
    (core.num.U64.from_be_bytes d).val = Interface.pingKey (d.val.map octet) := by
  have hl : (core.num.U64.from_be_bytes d).val = leNat (d.val.map U8.bv).reverse := by
    show (core.num.U64.from_be_bytes d).bv.toNat = _
    simp only [core.num.U64.from_be_bytes, BitVec.fromBEBytes]
    rw [← fromLEBytes_toNat]; rfl
  rw [hl, ← foldl_be]
  simp only [Interface.pingKey, Http2.beNat, Wire.beNat, List.map_map, List.foldl_map]
  congr 1
  funext acc b
  have hb := b.hBounds
  show acc * 256 + b.val = acc * 256 + (UInt8.ofNat b.val).toNat
  simp

#print axioms from_be_bytes_key

/-! ## The spec's side -/

/-- RFC 9113 section 6.7: the streams the spec lists as closed when a PING
is sent (`AcceptFrame`). -/
def closedNow (c : Connection) : List Nat :=
  (c.streams.keys (max c.localHigh c.remoteHigh)).filter
    fun sid => (c.streams sid).state != .idle && RfcState (c.streams sid).state == .closed

/-- RFC 9113 sections 6.7 and 10.5 (`AcceptFrame` on a sent PING): the PING
is remembered with the streams closed now, keeping the newest `PingLimit`. -/
def pingNext (c : Connection) (k : Nat) : Connection :=
  { c with
    pings := Recent (c.pings ++ [k])
    pingClosed := (c.pingClosed ++ [(k, closedNow c)]).drop
      ((c.pingClosed ++ [(k, closedNow c)]).length - PingLimit) }

/-- A connection that can still send. -/
def pingLive (c : Connection) : Bool := c.failure.isNone && !c.transportClosed

theorem ping_advance (c : Connection) (k : Nat) :
    Advance {} c (.frame .send 0 (.ping k)) =
      if pingLive c then ({ wire := [.frame 0 (.ping k)] }, pingNext c k) else ({}, c) := by
  unfold Advance pingLive
  by_cases hf : c.failure.isSome
  · have hn : c.failure.isNone = false := by cases e : c.failure <;> simp_all
    simp [hf, hn]
  · have hn : c.failure.isNone = true := by cases e : c.failure <;> simp_all
    by_cases ht : c.transportClosed
    · simp [hf, hn, ht]
    · simp [hf, hn, ht, Assemble, HandleFrame, control_not_ignored, FrameError, AcceptFrame,
        MaxWindow, CarriesFields, pingNext, closedNow]

theorem pingNext_same (c : Connection) (k : Nat) :
    (pingNext c k).streams = c.streams ∧ (pingNext c k).localHigh = c.localHigh ∧
      (pingNext c k).remoteHigh = c.remoteHigh ∧ (pingNext c k).failure = c.failure ∧
      (pingNext c k).transportClosed = c.transportClosed ∧ (pingNext c k).block = c.block ∧
      (pingNext c k).role = c.role :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The state a local submission is measured from: the queues emptied
(`attempted`). -/
abbrev cleared (a : Interface.State) : Interface.State :=
  { a with wire := [], events := [], processFields := [] }

/-- The spec's result of a PING of ours, under every option set. -/
theorem ping_attempted (bytes : B → List UInt8) (h : Represents bytes x a) (o : Options)
    (bs : Bytes) (hl : bs.length = 8) :
    attempted o a (.ping bs) =
      if pingLive a.engine then
        { a with
          engine := pingNext a.engine (Interface.pingKey bs)
          wire := a.wire ++ [.frame (.ping false bs)]
          content := contentAfter (cleared a) (.ping bs) (pingNext a.engine (Interface.pingKey bs)) }
      else
        { a with content := contentAfter (cleared a) (.ping bs) a.engine } := by
  by_cases hd : pingLive a.engine
  · have hfl : a.engine.failure = none := by
      simp only [pingLive, Bool.and_eq_true, Bool.not_eq_true'] at hd
      cases e : a.engine.failure <;> simp_all
    have htc : a.engine.transportClosed = false := by
      simp only [pingLive, Bool.and_eq_true, Bool.not_eq_true'] at hd; exact hd.2
    simp only [hd, ↓reduceIte]
    apply state_ext <;>
      simp [attempted, baseAdvance, ping_advance, hd, hl, enqueue, detectedCodes, hfl, htc,
        pingNext, Interface.transmission, emittedError, replaceError]
    all_goals
      exact fun hb => (h.fragmentsClear (Or.inl hb)).symm
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    apply state_ext <;>
      simp [attempted, baseAdvance, ping_advance, hd, hl, enqueue, detectedCodes]
    all_goals first
      | exact fragments_same bytes h _ rfl rfl rfl _ _ Iff.rfl Iff.rfl
      | (intro h1 h2; rw [h2] at h1; simp at h1)

/-! ## Forgetting the oldest PING -/

theorem set_get (v : alloc.vec.Vec Usize) (i : Usize) (y : Usize) (j : Nat) :
    (alloc.vec.Vec.set v i y).val[j]? = if i.val = j ∧ j < v.val.length then some y else v.val[j]? := by
  simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set]
  by_cases e : i.val = j
  · subst e; by_cases hl : i.val < v.val.length <;> simp [hl]
  · simp [e]

/-- The loop of `forget_oldest_ping`: from `i` on, each entry moves one place
toward the front; the last stays. -/
theorem forget_loop_spec : ∀ (k : Nat) (v : alloc.vec.Vec Usize) (i : Usize),
    8 - i.val = k → 1 ≤ i.val → i.val ≤ 8 → v.val.length = 8 →
    ∃ w, fictionet_engine_http2.Http2.forget_oldest_ping_loop v i = ok w ∧
      w.val.length = 8 ∧
      ∀ j, w.val[j]? = if i.val ≤ j + 1 ∧ j < 7 then v.val[j + 1]? else v.val[j]? := by
  intro k
  induction k with
  | zero =>
    intro v i hk h1 h8 hl
    rw [fictionet_engine_http2.Http2.forget_oldest_ping_loop]
    have hn : ¬ i < fictionet_engine_http2.PING_LIMIT := by
      rw [Http2EngineStarts.ping_limit_eq]; intro e
      have := (UScalar.lt_equiv _ _).mp e; simp at this; omega
    simp only [hn, ↓reduceIte]
    refine ⟨v, rfl, hl, fun j => ?_⟩
    split
    · omega
    · rfl
  | succ k ih =>
    intro v i hk h1 h8 hl
    rw [fictionet_engine_http2.Http2.forget_oldest_ping_loop]
    have hlt : i < fictionet_engine_http2.PING_LIMIT := by
      rw [Http2EngineStarts.ping_limit_eq]; exact (UScalar.lt_equiv _ _).mpr (by simp; omega)
    obtain ⟨i1, hi1, hi1v⟩ := usize_sub i 1#usize (by simp; omega)
    obtain ⟨i2, hi2, hi2v⟩ := usize_add i 1#usize (by have := usize_max_ge; simp; omega)
    simp at hi1v hi2v
    simp only [hlt, ↓reduceIte, index_ok v i (by omega), hi1, index_mut_ok v i1 (by omega), hi2,
      bind_ok]
    obtain ⟨w, hw, hwl, hwj⟩ := ih (alloc.vec.Vec.set v i1 v.val[i.val]) i2 (by omega) (by omega)
      (by omega) (by simp [hl])
    refine ⟨w, hw, hwl, fun j => ?_⟩
    rw [hwj j]
    have hsl : (alloc.vec.Vec.set v i1 v.val[i.val]).val.length = 8 := by simp [hl]
    by_cases e1 : j = i.val - 1
    · subst e1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
        set_get, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩),
        show i.val - 1 + 1 = i.val by omega, List.getElem?_eq_getElem (by omega)]
    · by_cases e3 : i.val ≤ j ∧ j < 7
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
          set_get, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          set_get, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- RFC 9113 section 10.5 (`Recent`): the oldest outstanding PING's slot
moves to the newest place and is reused. -/
theorem forget_oldest_spec (x : Conn B) (hl : x.ping_order.val.length = 8) :
    ∃ w, fictionet_engine_http2.Http2.forget_oldest_ping x =
        ok (x.ping_order.val[0]'(by omega), { x with ping_order := w }) ∧
      w.val = x.ping_order.val.drop 1 ++ x.ping_order.val.take 1 := by
  obtain ⟨w, hw, hwl, hwj⟩ := forget_loop_spec 7 x.ping_order 1#usize rfl (by simp) (by simp) hl
  obtain ⟨i7, h7, h7v⟩ := usize_sub fictionet_engine_http2.PING_LIMIT 1#usize
    (by rw [Http2EngineStarts.ping_limit_eq]; simp)
  have h7v' : i7.val = 7 := by rw [h7v, Http2EngineStarts.ping_limit_eq]; simp
  refine ⟨alloc.vec.Vec.set w i7 x.ping_order.val[0], ?_, ?_⟩
  · simp only [fictionet_engine_http2.Http2.forget_oldest_ping, index_ok x.ping_order 0#usize
      (by simp; omega), hw, h7, index_mut_ok w i7 (by omega), bind_ok]
    rfl
  · apply List.ext_getElem?
    intro j
    rw [set_get, hwj j, h7v', hwl]
    by_cases e : j < 7
    · rw [List.getElem?_append_left (by simp [hl]; omega), List.getElem?_drop]
      simp only [show ¬ (7 = j ∧ j < 8) by omega, ↓reduceIte]
      simp only [show (1#usize).val ≤ j + 1 ∧ j < 7 by simp; omega, and_self, ↓reduceIte]
      rw [Nat.add_comm]
    · by_cases e7 : j = 7
      · subst e7
        simp [hl]
      · simp only [show ¬ (7 = j ∧ j < 8) by omega, ↓reduceIte,
          show ¬ ((1#usize).val ≤ j + 1 ∧ j < 7) by omega]
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-! ## The closed streams a PING records -/

/-- A stored record the engine lists as closed for a PING (`closed_ids`):
not idle, and closed or refused. -/
def closedAt (t : Table) (s : Usize) : Bool :=
  holds t (fun r => !idleS r.state && closedS r.state) s

theorem closed_spec (s : fictionet_engine_http2.streams.State) :
    fictionet_engine_http2.streams.State.closed s = ok (closedS s) := by
  cases s <;> rfl

/-- The loop of `closed_ids`: the identifiers of the closed records from
position `i` on are written from `base + closed`. -/
theorem closed_ids_loop_spec (t : Table) (hs : Slots t) (base : Usize) :
    ∀ (k : Nat) (out : alloc.vec.Vec U32) (closed i : Usize),
      t.count.val - i.val = k → i.val ≤ t.count.val →
      base.val + closed.val + (((order t).drop i.val).filter (closedAt t)).length ≤
        out.val.length →
      ∃ n w, fictionet_engine_http2.streams.Streams.closed_ids_loop t out base closed i =
          ok (n, w) ∧
        n.val = closed.val + (((order t).drop i.val).filter (closedAt t)).length ∧
        w.val.length = out.val.length ∧
        ∀ j, w.val[j]? = if base.val + closed.val ≤ j ∧ j < base.val + n.val then
            ((((order t).drop i.val).filter (closedAt t)).map (idAt t))[j - (base.val + closed.val)]?
          else out.val[j]? := by
  intro k
  induction k with
  | zero =>
    intro out closed i hk hle hroom
    rw [fictionet_engine_http2.streams.Streams.closed_ids_loop]
    have hn : ¬ i < t.count := by intro e; have := (UScalar.lt_equiv _ _).mp e; omega
    have hd : (order t).drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      simp only [order, List.length_take]; omega
    simp only [hn, ↓reduceIte, hd, List.filter_nil, List.length_nil, Nat.add_zero]
    refine ⟨closed, out, rfl, rfl, rfl, fun j => ?_⟩
    simp only [show ¬ (base.val + closed.val ≤ j ∧ j < base.val + closed.val) by omega,
      ↓reduceIte]
  | succ k ih =>
    intro out closed i hk hle hroom
    rw [fictionet_engine_http2.streams.Streams.closed_ids_loop]
    have hlt : i < t.count := (UScalar.lt_equiv _ _).mpr (by omega)
    have hcl : t.count.val ≤ t.order.val.length := by have := hs.counted; omega
    have hil : i.val < t.order.val.length := by omega
    obtain ⟨s, hsd⟩ : ∃ s, t.order.val[i.val] = s := ⟨_, rfl⟩
    have hil' : i.val < (order t).length := by simp [order]; omega
    have hdrop : (order t).drop i.val = s :: (order t).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hil']; congr 1; simp [order, ← hsd]
    have hsm : s ∈ order t := by
      simp only [order]; exact List.mem_iff_getElem.mpr ⟨i.val, by simp; omega, by simp [← hsd]⟩
    have hsl := order_mem_lt t hs s hsm
    have hrl : s.val < t.records.val.length := by rw [hs.records]; exact hsl
    have hidl : s.val < t.ids.val.length := by rw [hs.ids]; exact hsl
    obtain ⟨i2, hi2, hi2v⟩ := usize_add i 1#usize
      (by have := alloc.vec.Vec.property t.order; simp; omega)
    simp at hi2v
    have hcb : (decide ¬idleS t.records.val[s.val].state = true &&
        closedS t.records.val[s.val].state) = closedAt t s := by
      simp only [closedAt, holds, List.getElem?_eq_getElem hrl, Option.any_some]
      cases idleS t.records.val[s.val].state <;> rfl
    rw [hdrop] at hroom ⊢
    simp only [hlt, ↓reduceIte, index_ok t.order i hil, hsd, index_ok t.records s hrl, idle_spec,
      closed_spec, bind_ok, hcb]
    by_cases hc : closedAt t s = true
    · simp only [List.filter_cons, hc, ↓reduceIte, List.length_cons] at hroom ⊢
      obtain ⟨p, hp, hpv⟩ := usize_add base closed
        (by have := alloc.vec.Vec.property out; omega)
      obtain ⟨c2, hc2, hc2v⟩ := usize_add closed 1#usize
        (by have := alloc.vec.Vec.property out; simp; omega)
      simp at hc2v
      have hpl : p.val < out.val.length := by omega
      simp only [index_ok t.ids s hidl, hp, index_mut_ok out p hpl, hc2, hi2, bind_ok]
      obtain ⟨n, w, hrun, hn, hwl, hwj⟩ := ih (alloc.vec.Vec.set out p t.ids.val[s.val]) c2 i2
        (by omega) (by omega) (by simp [hc2v, hi2v]; omega)
      rw [hi2v] at hn hwj
      refine ⟨n, w, by simpa using hrun, by rw [hn, hc2v]; omega, by rw [hwl]; simp, fun j => ?_⟩
      rw [hwj j, hc2v]
      by_cases e : j = base.val + closed.val
      · subst e
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), Nat.sub_self]
        simp only [alloc.vec.Vec.set_val_eq, hpv, List.map_cons,
          List.getElem?_cons_zero]
        simp [idAt, List.getElem?_eq_getElem hidl]
        exact List.getElem?_set_self (by omega)
      · simp only [alloc.vec.Vec.set_val_eq, hpv, List.getElem?_set_ne (Ne.symm e)]
        by_cases r : base.val + (closed.val + 1) ≤ j ∧ j < base.val + n.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true r), ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
          obtain ⟨m, rfl⟩ : ∃ m, j = base.val + (closed.val + 1) + m :=
            ⟨j - (base.val + (closed.val + 1)), by omega⟩
          rw [show base.val + (closed.val + 1) + m - (base.val + closed.val) = m + 1 by omega,
            show base.val + (closed.val + 1) + m - (base.val + (closed.val + 1)) = m by omega]
          simp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false r), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · simp only [List.filter_cons, hc, Bool.false_eq_true, ↓reduceIte] at hroom ⊢
      simp only [hi2, bind_ok]
      obtain ⟨n, w, hrun, hn, hwl, hwj⟩ := ih out closed i2 (by omega) (by omega)
        (by rw [hi2v]; exact hroom)
      rw [hi2v] at hn hwj
      exact ⟨n, w, hrun, hn, hwl, hwj⟩

/-- RFC 9113 section 5.2 (`localReady`): a PING of ours is ready exactly when
the connection can still send. -/
theorem ping_ready (o : Options) (a : Interface.State) (bs : Bytes) (hl : bs.length = 8) :
    localReady o a (.ping bs) = pingLive a.engine := by
  by_cases hd : pingLive a.engine <;>
    simp [localReady, baseAdvance, ping_advance, hd, hl, enqueue]

/-! ## The closed streams, both sides -/

theorem closed_ids_spec (t : Table) (hs : Slots t) (base : Usize) (out : alloc.vec.Vec U32)
    (hroom : base.val + ((order t).filter (closedAt t)).length ≤ out.val.length) :
    ∃ n w, fictionet_engine_http2.streams.Streams.closed_ids t out base = ok (n, w) ∧
      n.val = ((order t).filter (closedAt t)).length ∧ w.val.length = out.val.length ∧
      ∀ j, w.val[j]? = if base.val ≤ j ∧ j < base.val + n.val then
          (((order t).filter (closedAt t)).map (idAt t))[j - base.val]? else out.val[j]? := by
  obtain ⟨n, w, hrun, hn, hwl, hwj⟩ :=
    closed_ids_loop_spec t hs base _ out 0#usize 0#usize rfl (by simp) (by simpa using hroom)
  refine ⟨n, w, hrun, by simpa using hn, hwl, fun j => ?_⟩
  simpa using hwj j

/-- RFC 9113 section 6.7: the spec's closed streams at a PING are the stored
records the engine lists, in identifier order. -/
theorem closedNow_eq (bytes : B → List UInt8) (h : Represents bytes x a) :
    closedNow a.engine = ((order x.streams).filter (closedAt x.streams)).map (idOf x.streams) := by
  have hhigh : ∀ s ∈ order x.streams,
      idOf x.streams s ≤ max a.engine.localHigh a.engine.remoteHigh := by
    intro s hs
    have hn := (h.named s hs).2
    rw [h.localHigh, h.remoteHigh]
    split at hn <;> omega
  have hk := keys_filter x.streams h.slots a.engine.streams h.records
    (fun st => st.state != .idle && RfcState st.state == .closed) rfl _ hhigh
  unfold closedNow
  rw [hk]
  congr 1
  apply List.filter_congr
  intro s hs
  have hl : s.val < x.streams.records.val.length := by
    rw [h.slots.records]; exact order_mem_lt _ h.slots s hs
  rw [recordOf_at x.streams s hl]
  simp only [closedAt, holds, List.getElem?_eq_getElem hl, Option.any_some]
  generalize x.streams.records.val[s.val] = r
  show ((stream r).state != .idle && RfcState (stream r).state == .closed) = _
  simp only [stream]
  cases r.state <;> rfl

/-! ## Remembering a PING -/

/-- The PING bookkeeping of `Represents`, for the connection `c`. -/
structure PingsAre (x : Conn B) (c : Connection) : Prop where
  slots : (x.ping_order.val.map (·.val)).Perm (List.range PingLimit)
  count : x.ping_count.val ≤ PingLimit
  room : x.ping_closed.val.length = PingLimit * x.limits.streams.val ∧
    ∀ slot < PingLimit, ((x.pings.val[slot]?).map (·.closed.val)).getD 0 ≤ x.limits.streams.val
  pings : c.pings = (List.range x.ping_count.val).map (fun i => pingKey x (pingSlot x i))
  closed : c.pingClosed = (List.range x.ping_count.val).map (fun i =>
    (pingKey x (pingSlot x i), pingClosedOf x (pingSlot x i)))

theorem pingsAre (bytes : B → List UInt8) (h : Represents bytes x a) : PingsAre x a.engine :=
  ⟨h.pingSlots, h.pingCount, h.pingRoom, h.pings, h.pingClosed⟩

theorem ping_order_length (h : PingsAre x c) : x.ping_order.val.length = 8 := by
  have := h.slots.length_eq; simpa [PingLimit] using this

theorem slot_at (h : PingsAre x c) (i : Nat) (hi : i < 8) :
    ∃ hl : i < x.ping_order.val.length, (x.ping_order.val[i]'hl).val = pingSlot x i ∧
      pingSlot x i < 8 := by
  have hl : i < x.ping_order.val.length := by rw [ping_order_length h]; exact hi
  refine ⟨hl, by simp [pingSlot, List.getElem?_eq_getElem hl], ?_⟩
  have hm : (x.ping_order.val[i]'hl).val ∈ List.range PingLimit :=
    h.slots.subset (List.mem_map.mpr ⟨_, List.getElem_mem hl, rfl⟩)
  simp only [List.mem_range, PingLimit] at hm
  simpa [pingSlot, List.getElem?_eq_getElem hl] using hm

theorem slot_ne (h : PingsAre x c) (i j : Nat) (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    pingSlot x i ≠ pingSlot x j := by
  obtain ⟨hli, hvi, -⟩ := slot_at h i hi
  obtain ⟨hlj, hvj, -⟩ := slot_at h j hj
  have hnd : (x.ping_order.val.map (·.val)).Nodup := h.slots.nodup_iff.mpr List.nodup_range
  intro e
  rw [← hvi, ← hvj] at e
  have hi' : i < (x.ping_order.val.map (·.val)).length := by simpa using hli
  have hj' : j < (x.ping_order.val.map (·.val)).length := by simpa using hlj
  have := (List.Nodup.getElem_inj_iff hnd (hi := hi') (hj := hj')).mp (by simpa using e)
  exact hne this

/-- Blocks of `ping_closed` of different slots do not overlap. -/
theorem block_apart {s t S j n : Nat} (hne : s ≠ t) (hj : j < S) (hn : n ≤ S) :
    ¬ (t * S ≤ s * S + j ∧ s * S + j < t * S + n) := by
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := Nat.mul_le_mul_right S (show s + 1 ≤ t by omega); rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right S (show t + 1 ≤ s by omega); rw [Nat.succ_mul] at this; omega

theorem drop_take_congr {α : Type} (L1 L2 : List α) (b c : Nat)
    (h : ∀ j < c, L1[b + j]? = L2[b + j]?) : (L1.drop b).take c = (L2.drop b).take c := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact h j (by omega)
  · rfl

/-- What `remember_ping` writes for the PING in `slot`, given the closed
identifiers `n` and the new `ping_closed` `w`, with the rest of `y` kept. -/
theorem remembered (y : Conn B) (c : Connection) (hp : PingsAre y c) (slot : Usize)
    (hslot : slot.val < 8) (key : U64) (n : Usize) (w : alloc.vec.Vec U32)
    (L : List U32) (hn : n.val = L.length) (hnS : n.val ≤ y.limits.streams.val)
    (hwl : w.val.length = y.ping_closed.val.length)
    (hwj : ∀ j, w.val[j]? = if slot.val * y.limits.streams.val ≤ j ∧
        j < slot.val * y.limits.streams.val + n.val then L[j - slot.val * y.limits.streams.val]?
        else y.ping_closed.val[j]?)
    (ps : Array fictionet_engine_http2.Ping 8#usize)
    (hps : ps.val = y.pings.val.set slot.val ⟨key, n⟩) (z : Conn B)
    (hz : z.pings = ps) (hzc : z.ping_closed = w) (hzl : z.limits = y.limits) :
    (∀ s, s < 8 → s ≠ slot.val → pingKey z s = pingKey y s ∧ pingClosedOf z s = pingClosedOf y s) ∧
      pingKey z slot.val = key.val ∧ pingClosedOf z slot.val = L.map (·.val) ∧
      z.ping_closed.val.length = PingLimit * z.limits.streams.val ∧
      ∀ s < PingLimit, ((z.pings.val[s]?).map (·.closed.val)).getD 0 ≤ z.limits.streams.val := by
  have hpl : y.pings.val.length = 8 := by simp
  have hget : ∀ s, z.pings.val[s]? = if s = slot.val then some ⟨key, n⟩ else y.pings.val[s]? := by
    intro s
    rw [hz, hps, List.getElem?_set]
    by_cases e : slot.val = s
    · subst e; simp [hpl, hslot]
    · simp [e, Ne.symm e]
  refine ⟨fun s hs hne => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [Http2EngineView.pingKey, hget s, hne]
  · simp only [pingClosedOf, hget s, hne, ↓reduceIte, hzc, hzl]
    congr 1
    apply drop_take_congr
    intro j hj
    rw [hwj]
    have hc := hp.room.2 s (by simpa [PingLimit] using hs)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (block_apart hne (by omega) hnS))]
  · simp [Http2EngineView.pingKey, hget]
  · simp only [pingClosedOf, hget, ↓reduceIte, Option.map_some, Option.getD_some, hzc, hzl]
    congr 1
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_take, List.getElem?_drop, hwj]
    by_cases e : j < n.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true e), ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]; congr 1; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false e), List.getElem?_eq_none (by omega)]
  · rw [hzc, hwl, hp.room.1, hzl]
  · intro s hs
    rw [hget s, hzl]
    split
    · simpa using hnS
    · exact hp.room.2 s hs

/-- The closed identifiers a PING records, as the engine lists them. -/
def closedIds (t : Table) : List U32 := ((order t).filter (closedAt t)).map (idAt t)

theorem closedIds_val (bytes : B → List UInt8) (h : Represents bytes x a) :
    (closedIds x.streams).map (·.val) = closedNow a.engine := by
  rw [closedNow_eq bytes h, closedIds, List.map_map]
  apply List.map_congr_left
  intro s _
  exact idAt_val x.streams s

theorem closedIds_length (bytes : B → List UInt8) (h : Represents bytes x a) :
    (closedIds x.streams).length ≤ x.limits.streams.val := by
  have h1 : ((order x.streams).filter (closedAt x.streams)).length ≤ (order x.streams).length :=
    List.length_filter_le _ _
  have h2 := Http2EngineFits.order_length x.streams h.slots
  have h3 := h.slots.counted
  have h4 := h.tableRoom
  simp only [closedIds, List.length_map]
  omega

/-- `closed_ids` into the block of `slot`, and the PING written there. -/
theorem write_spec (bytes : B → List UInt8) (h : Represents bytes x a) (y : Conn B)
    (hys : y.streams = x.streams) (hyc : y.ping_closed = x.ping_closed)
    (hyl : y.limits = x.limits) (hyp : y.pings = x.pings) (slot : Usize) (hslot : slot.val < 8)
    (key : U64) :
    ∃ n w ps, (do
        let base ← slot * y.limits.streams
        let (closed, v) ← fictionet_engine_http2.streams.Streams.closed_ids y.streams y.ping_closed base
        let a ← Array.update y.pings slot ({ key, closed } : fictionet_engine_http2.Ping)
        ok { y with pings := a, ping_closed := v }) =
        ok { y with pings := ps, ping_closed := w } ∧
      n.val = (closedIds x.streams).length ∧ n.val ≤ x.limits.streams.val ∧
      w.val.length = x.ping_closed.val.length ∧
      (∀ j, w.val[j]? = if slot.val * x.limits.streams.val ≤ j ∧
          j < slot.val * x.limits.streams.val + n.val then
          (closedIds x.streams)[j - slot.val * x.limits.streams.val]? else x.ping_closed.val[j]?) ∧
      ps.val = x.pings.val.set slot.val ⟨key, n⟩ := by
  have hS := h.limitsRoom.2
  have hlen := closedIds_length bytes h
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.mul_spec (x := slot) (y := y.limits.streams)
    (by rw [hyl]; have := usize_max_ge; have := Nat.mul_le_mul (show slot.val ≤ 8 by omega) hS
        simp only [UScalar.max_USize_eq] at *; omega))
  have hbv' : b.val = slot.val * x.limits.streams.val := by rw [hbv, hyl]
  have hroom : b.val + ((order x.streams).filter (closedAt x.streams)).length ≤
      x.ping_closed.val.length := by
    rw [h.pingRoom.1, hbv']
    have := Nat.mul_le_mul_right x.limits.streams.val (show slot.val + 1 ≤ 8 by omega)
    rw [Nat.succ_mul] at this
    simp only [closedIds, List.length_map] at hlen
    simp only [PingLimit]
    omega
  obtain ⟨n, w, hrun, hn, hwl, hwj⟩ := closed_ids_spec x.streams h.slots b x.ping_closed hroom
  obtain ⟨ps, hps, hpsv⟩ := ok_of_spec (Array.update_spec y.pings slot
    ({ key, closed := n } : fictionet_engine_http2.Ping) (by simp; omega))
  refine ⟨n, w, ps, ?_, by rw [hn]; simp [closedIds], by rw [hn]; simpa [closedIds] using hlen,
    hwl, fun j => by rw [hwj j, hbv']; rfl, by rw [hpsv, Array.set_val_eq, hyp]⟩
  simp only [hb, hys, hyc, hrun, bind_ok]
  simp [hps]

theorem drop_short {α : Type} (l : List α) (hl : l.length ≤ PingLimit) :
    l.drop (l.length - PingLimit) = l := by
  rw [Nat.sub_eq_zero_of_le hl, List.drop_zero]

theorem drop_full {α : Type} (l : List α) (hl : l.length = PingLimit + 1) :
    l.drop (l.length - PingLimit) = l.drop 1 := by
  rw [hl, Nat.add_sub_cancel_left]

/-- The engine after a PING is queued (`q`, `r`) and remembered. -/
abbrev withPings (x : Conn B) (q : U64) (r : Fifo (fictionet_engine_http2.Transmission B))
    (po : alloc.vec.Vec Usize) (pc : Usize) (ps : Std.Array fictionet_engine_http2.Ping 8#usize)
    (pcl : alloc.vec.Vec U32) : Conn B :=
  { x with
    queued_bytes := q
    wire := r
    ping_order := po
    ping_count := pc
    pings := ps
    ping_closed := pcl }

/-- RFC 9113 sections 6.7 and 10.5: `Http2::remember_ping` is the spec's
`pingNext`: the PING is remembered with the streams closed now, and the
oldest is forgotten when `PingLimit` are outstanding. -/
theorem remember_spec (bytes : B → List UInt8) (h : Represents bytes x a) (q : U64)
    (r : Fifo (fictionet_engine_http2.Transmission B)) (key : U64) :
    ∃ po pc ps pcl, fictionet_engine_http2.Http2.remember_ping
        { x with queued_bytes := q, wire := r } key =
        ok (withPings x q r po pc ps pcl) ∧
      PingsAre (withPings x q r po pc ps pcl) (pingNext a.engine key.val) := by
  have hp := pingsAre bytes h
  have hval := closedIds_val bytes h
  have hcnt := hp.count
  simp only [PingLimit] at hcnt
  by_cases hc : x.ping_count.val < 8
  · obtain ⟨hl0, hv0, hslt⟩ := slot_at hp _ hc
    have hlt : x.ping_count < fictionet_engine_http2.PING_LIMIT := by
      rw [Http2EngineStarts.ping_limit_eq]; exact (UScalar.lt_equiv _ _).mpr (by simpa using hc)
    obtain ⟨i, hi, hiv⟩ := usize_add x.ping_count 1#usize (by have := usize_max_ge; simp; omega)
    simp at hiv
    obtain ⟨n, w, ps, hrun, hn, hnS, hwl, hwj, hps⟩ := write_spec bytes h
      { { x with queued_bytes := q, wire := r } with ping_count := i } rfl rfl rfl rfl
      (x.ping_order.val[x.ping_count.val]'hl0) (by rw [hv0]; exact hslt) key
    refine ⟨x.ping_order, i, ps, w, ?_, ?_⟩
    · simp only [fictionet_engine_http2.Http2.remember_ping, hlt, ↓reduceIte,
        index_ok x.ping_order x.ping_count hl0, hi, bind_ok]
      exact hrun
    · obtain ⟨hother, hkey, hclosed, hroom1, hroom2⟩ := remembered x a.engine hp
        (x.ping_order.val[x.ping_count.val]'hl0) (by rw [hv0]; exact hslt) key n w
        (closedIds x.streams) hn hnS hwl hwj ps hps (withPings x q r x.ping_order i ps w) rfl rfl rfl
      rw [hv0] at hother hkey hclosed
      have hsame : ∀ j, j < x.ping_count.val →
          Http2EngineView.pingKey (withPings x q r x.ping_order i ps w) (pingSlot x j) =
            Http2EngineView.pingKey x (pingSlot x j) ∧
          pingClosedOf (withPings x q r x.ping_order i ps w) (pingSlot x j) =
            pingClosedOf x (pingSlot x j) := fun j hj =>
        hother _ (slot_at hp j (by omega)).2.2 (slot_ne hp j _ (by omega) hc (by omega))
      refine ⟨hp.slots, by simp [hiv, PingLimit]; omega, ⟨hroom1, hroom2⟩, ?_, ?_⟩
      · show Recent (a.engine.pings ++ [key.val]) = _
        rw [hp.pings, Recent, Admission.keepRecent, drop_short _ (by simp [PingLimit]; omega),
          hiv, List.range_succ, List.map_append, List.map_singleton]
        congr 1
        · apply List.map_congr_left
          intro j hj
          exact ((hsame j (List.mem_range.mp hj)).1).symm
        · exact congrArg (· :: []) hkey.symm
      · show (a.engine.pingClosed ++ [(key.val, closedNow a.engine)]).drop _ = _
        rw [hp.closed, drop_short _ (by simp [PingLimit]; omega), hiv, List.range_succ,
          List.map_append, List.map_singleton]
        congr 1
        · apply List.map_congr_left
          intro j hj
          obtain ⟨e1, e2⟩ := hsame j (List.mem_range.mp hj)
          exact Prod.ext e1.symm e2.symm
        · show [(key.val, closedNow a.engine)] = [(Http2EngineView.pingKey (withPings x q r x.ping_order i ps w) (pingSlot x x.ping_count.val), pingClosedOf (withPings x q r x.ping_order i ps w) (pingSlot x x.ping_count.val))]
          rw [hkey, hclosed, hval]
  · have hc8 : x.ping_count.val = 8 := by omega
    have hge : ¬ x.ping_count < fictionet_engine_http2.PING_LIMIT := by
      rw [Http2EngineStarts.ping_limit_eq]; intro e
      have := (UScalar.lt_equiv _ _).mp e; simp at this; omega
    obtain ⟨hl0, hv0, hslt⟩ := slot_at hp 0 (by omega)
    obtain ⟨w0, hf, hw0⟩ := forget_oldest_spec { x with queued_bytes := q, wire := r }
      (by have hol := ping_order_length hp; exact hol)
    obtain ⟨n, w, ps, hrun, hn, hnS, hwl, hwj, hps⟩ := write_spec bytes h
      { { x with queued_bytes := q, wire := r } with ping_order := w0 } rfl rfl rfl rfl
      (x.ping_order.val[0]'hl0) (by rw [hv0]; exact hslt) key
    refine ⟨w0, x.ping_count, ps, w, ?_, ?_⟩
    · simp only [fictionet_engine_http2.Http2.remember_ping, hge, ↓reduceIte, hf, bind_ok]
      simpa using hrun
    · let z : Conn B := withPings x q r w0 x.ping_count ps w
      obtain ⟨hother, hkey, hclosed, hroom1, hroom2⟩ := remembered x a.engine hp
        (x.ping_order.val[0]'hl0) (by rw [hv0]; exact hslt) key n w
        (closedIds x.streams) hn hnS hwl hwj ps hps z rfl rfl rfl
      rw [hv0] at hother hkey hclosed
      have hol := ping_order_length hp
      have hzs : ∀ j, j < 7 → pingSlot z j = pingSlot x (j + 1) := by
        intro j hj
        simp only [z, pingSlot, hw0]
        rw [List.getElem?_append_left (by simp [hol]; omega), List.getElem?_drop, Nat.add_comm]
      have hz7 : pingSlot z 7 = pingSlot x 0 := by
        simp only [z, pingSlot, hw0]
        rw [List.getElem?_append_right (by simp [hol])]
        simp [hol]
      have hsame : ∀ j, j < 7 →
          Http2EngineView.pingKey z (pingSlot z j) = Http2EngineView.pingKey x (pingSlot x (j + 1)) ∧
          pingClosedOf z (pingSlot z j) = pingClosedOf x (pingSlot x (j + 1)) := fun j hj => by
        rw [hzs j hj]
        exact hother _ (slot_at hp (j + 1) (by omega)).2.2 (slot_ne hp (j + 1) 0 (by omega)
          (by omega) (by omega))
      have hperm : (w0.val.map (·.val)).Perm (List.range PingLimit) := by
        rw [hw0, List.map_append]
        refine List.perm_append_comm.trans ?_
        rw [← List.map_append, List.take_append_drop]
        exact hp.slots
      refine ⟨hperm, hp.count, ⟨hroom1, hroom2⟩, ?_, ?_⟩
      · show Recent (a.engine.pings ++ [key.val]) = _
        rw [hp.pings, Recent, Admission.keepRecent, drop_full _ (by simp [hc8, PingLimit])]
        show _ = (List.range x.ping_count.val).map (fun i => Http2EngineView.pingKey z (pingSlot z i))
        rw [hc8]
        conv_rhs => rw [List.range_succ (n := 7)]
        conv_lhs => rw [List.range_succ_eq_map]
        rw [List.map_append,
          List.map_singleton, List.map_cons, List.cons_append, List.drop_one, List.tail_cons,
          List.map_map]
        congr 1
        · apply List.map_congr_left
          intro j hj
          exact (hsame j (List.mem_range.mp hj)).1.symm
        · rw [hz7, hkey]
      · show (a.engine.pingClosed ++ [(key.val, closedNow a.engine)]).drop _ = _
        rw [hp.closed, drop_full _ (by simp [hc8, PingLimit])]
        show _ = (List.range x.ping_count.val).map (fun i =>
          (Http2EngineView.pingKey z (pingSlot z i), pingClosedOf z (pingSlot z i)))
        rw [hc8]
        conv_rhs => rw [List.range_succ (n := 7)]
        conv_lhs => rw [List.range_succ_eq_map]
        rw [List.map_append,
          List.map_singleton, List.map_cons, List.cons_append, List.drop_one, List.tail_cons,
          List.map_map]
        congr 1
        · apply List.map_congr_left
          intro j hj
          obtain ⟨e1, e2⟩ := hsame j (List.mem_range.mp hj)
          exact Prod.ext e1.symm e2.symm
        · rw [hz7, hkey, hclosed, hval]

#print axioms remember_spec

/-! ## `ping`, both sides -/

/-- A PING of ours measures as one more descriptor and its eight octets. -/
theorem measures_ping (t t' : Interface.State) (c : fictionet_engine_http2.Candidate)
    (m : Measures t c) (wf : Interface.Transmission) (hw : t'.wire = t.wire ++ [wf])
    (hb : transmissionBytes wf = 8) (he : t'.events = t.events)
    (hpf : t'.processFields = t.processFields) (hs : stored t'.engine = stored t.engine)
    (hf : t'.fragments = t.fragments) (hr : receiveReservation t' = receiveReservation t)
    (i : Usize) (hi : i.val = c.work.val + 1) (i1 : U64) (hi1 : i1.val = c.queued_bytes.val + 8) :
    Measures t' { c with work := i, queued_bytes := i1 } :=
  ⟨by simp only [outputWork, hw, he, hpf, List.length_append, List.length_singleton, hi,
      ← m.work]; omega,
   by rw [hs]; exact m.stored, by rw [hf]; exact m.frames, by rw [hf]; exact m.octets,
   by simp only [queuedBytes, hw, he, hpf, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, hb, hi1, ← m.queued]; omega,
   by rw [hr]; exact m.reservation⟩

/-- RFC 9113 section 6.7, a PING of ours, both sides: taken exactly when the
connection can still send and the PING with its eight octets fits the
budgets; it is queued and remembered with the streams closed now
(`AcceptFrame`), the oldest forgotten past `PingLimit`. -/
theorem ping_steps (bytes : B → List UInt8) (d : Std.Array U8 8#usize) :
    StepRefines bytes (.Ping d) := by
  apply of_local bytes _ rfl rfl
  intro x a h _
  have hl : (d.val.map octet).length = 8 := by simp
  obtain ⟨c, hcur, hm, hw⟩ := current_spec bytes x a h
  have hlive : pingLive a.engine = (x.failure.isNone && !x.transport_closed) := by
    simp only [pingLive, failure_none bytes h, h.transportClosed]
  by_cases hd : pingLive a.engine = true
  · have hf : x.failure = none := by
      rw [hlive] at hd; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
      cases e : x.failure <;> simp_all
    have htc : x.transport_closed = false := by
      rw [hlive] at hd; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd; exact hd.2
    let bs := d.val.map octet
    let k := Interface.pingKey bs
    let a'' : Interface.State :=
      { a with content := contentAfter (cleared a) (.ping bs) (pingNext a.engine k) }
    let a' : Interface.State :=
      { a'' with
        engine := pingNext a.engine k
        wire := a.wire ++ [.frame (.ping false bs)] }
    have hatt : ∀ o, attempted o a (input (.Ping d)) = a' := fun o => by
      rw [input, ping_attempted bytes h o _ hl]
      simp only [hd, ↓reduceIte]
      rfl
    obtain ⟨hcont, hget⟩ := content_failed_same bytes h (cleared a) rfl (.ping bs)
      (pingNext a.engine k) (by intro f d e; cases e) (by intro _ _ e; cases e) (fun _ => rfl)
    have hrepq : Represents bytes x a'' :=
      { h with
        content := hcont
        failedEmpty := fun j hj => (hget j).trans (h.failedEmpty j hj) }
    have hmq : Measures a'' c := by
      obtain ⟨c', hc', hm', -⟩ := current_spec bytes x _ hrepq
      rw [hcur] at hc'
      rw [Result.ok_injective hc']
      exact hm'
    have room := h.limitsRoom
    have hmax := usize_max_ge
    unfold queueCapacity at hw
    obtain ⟨i, hi, hiv⟩ := usize_add c.work 1#usize (by simp; omega)
    have hqr := h.queuedRoom
    rw [hf] at hqr
    simp only [Option.isNone_none, ↓reduceIte] at hqr
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.add_spec (x := c.queued_bytes) (y := 8#u64)
      (by rw [← hm.queued, ← h.queuedBytes]; scalar_tac))
    have hma : Measures a' { c with work := i, queued_bytes := i1 } :=
      measures_ping a'' a' c hmq _ rfl
        (by simp [transmissionBytes, Http2.Frame.payload, bs]) rfl rfl rfl rfl rfl i
        (by simpa using hiv) i1 (by simpa using hi1v)
    have hfits := fits_spec bytes x a a' h _ hma
    have hstep : ∀ y, fictionet_engine_http2.Http2.ping x d = y ↔
        (if fits a a' = true then
          (do let self1 ← fictionet_engine_http2.Http2.queue x
                (fictionet_engine_http2.Transmission.Ping false d)
              let self2 ← fictionet_engine_http2.Http2.remember_ping self1
                (core.num.U64.from_be_bytes d)
              ok (true, self2))
        else ok (false, x)) = y := by
      intro y
      simp only [fictionet_engine_http2.Http2.ping, hf, htc, core.option.Option.is_none, hcur, hi,
        hi1, hfits, bind_ok, lift]
      rfl
    cases hfit : fits a a'
    · refine ⟨true, a', x, by simp [input], fun o => by rw [input, ping_ready o a _ hl, hd],
        hatt, fun hc => by simp [hfit] at hc, ?_⟩
      have hp := (hstep _).mp rfl
      simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hp
      simp [fictionet_engine_http2.Http2.step, ← hp, hfit]
    · obtain ⟨ws, wos, wfs, hws, hwos, hwfs, haw, hwc, hag⟩ := h.wire
      have hd' := fits_descriptors a a' hfit
      simp only [descriptorsFit, Bool.and_eq_true, decide_eq_true_eq] at hd'
      have hwk := hd'.1.1.1
      rw [h.outputLimit] at hwk
      have hwl : a'.wire.length = ws.length + 1 := by simp [a', haw, Http2EngineWire.length_transmissionsOf]
      have hroom : ws.length < x.wire.slots.val.length := by
        rw [h.wireRoom]; unfold queueCapacity; simp only [outputWork] at hwk; omega
      have hres := fits_resources a a' hfit
      simp only [resourceFits, Bool.and_eq_true, decide_eq_true_eq] at hres
      have hqa : queuedBytes a' = queuedBytes a + 8 := by
        simp [queuedBytes, a', a'', transmissionBytes, Http2.Frame.payload, bs]; omega
      obtain ⟨q, r, hq, hqv, hrh, hrl⟩ := queue_spec x
        (fictionet_engine_http2.Transmission.Ping false d) ws hws hroom 8#u64 rfl
        (by have := h.queuedBytes; scalar_tac)
      obtain ⟨po, pc, ps, pcl, hrem, hpa⟩ := remember_spec bytes h q r
        (core.num.U64.from_be_bytes d)
      rw [from_be_bytes_key d] at hpa
      have hrep : Represents bytes (withPings x q r po pc ps pcl) a' :=
        { h with
          content := hcont
          failedEmpty := fun j hj => (hget j).trans (h.failedEmpty j hj)
          pingSlots := hpa.slots
          pingCount := hpa.count
          pingRoom := hpa.room
          pings := hpa.pings
          pingClosed := hpa.closed
          wire := ⟨ws ++ [.Ping false d], wos, wfs, hrh, hwos, hwfs,
            by
              rw [Http2EngineWire.transmissionsOf_snoc bytes x.role ws wos wfs _ hag hwc]
              simp [a', haw, Http2EngineView.transmission, bs],
            by rw [Http2EngineWire.wireCarried_append, hwc]; rfl,
            by simpa using (Http2EngineWire.wireAgrees_append bytes [.Ping false d] []
              (by exact ⟨trivial, trivial⟩) ws wfs hag (congrArg Prod.snd hwc))⟩
          wireFieldsRoom := h.wireFieldsRoom
          queuedBytes := by
            show q.val = queuedBytes a'
            rw [hqv, hqa, h.queuedBytes]; rfl
          queuedRoom := by
            show q.val + (if x.failure.isNone then 8 else 0) ≤ 2 ^ 63
            have hob := h.outputBytesRoom
            rw [h.outputByteLimit] at hres
            rw [hf, hqv, show (8#u64 : U64).val = 8 from rfl]
            simp only [Option.isNone_none, ↓reduceIte]
            have h8 : x.queued_bytes.val + 8 ≤ x.limits.output_bytes.val := by
              have h1 := hres.1; rw [hqa, ← h.queuedBytes] at h1; exact h1
            have := h.queuedBytes
            omega
          wireRoom := by
            show r.slots.val.length = queueCapacity x
            rw [hrl]; exact h.wireRoom }
      refine ⟨true, a', withPings x q r po pc ps pcl, by simp [input],
        fun o => by rw [input, ping_ready o a _ hl, hd], hatt, fun _ => hrep, ?_⟩
      have hp := (hstep _).mp rfl
      simp only [hfit, ↓reduceIte, hq, hrem, bind_ok] at hp
      simp [fictionet_engine_http2.Http2.step, ← hp, hfit]
  · have hd' : pingLive a.engine = false := by simpa using hd
    refine ⟨false, { a with content := contentAfter (cleared a) (.ping (d.val.map octet)) a.engine },
      x, by simp [input], fun o => by rw [input, ping_ready o a _ hl, hd'],
      fun o => by rw [input, ping_attempted bytes h o _ hl, hd']; rfl,
      fun hc => by simp at hc, ?_⟩
    rw [hlive] at hd'
    have hc : ¬ ((x.failure.isNone && decide ¬x.transport_closed = true) = true) := by
      cases e : x.failure <;> cases e' : x.transport_closed <;> simp_all
    have hp : fictionet_engine_http2.Http2.ping x d = ok (false, x) := by
      simp only [fictionet_engine_http2.Http2.ping, core.option.Option.is_none, hc, Bool.false_eq_true, ↓reduceIte]
    simp [fictionet_engine_http2.Http2.step, hp]

#print axioms ping_steps

/-- The Rust inputs with a step theorem: every one but `SendHeaders`, whose
theorem (`send_headers_steps`) is step 3.4 of the brief. `step_refines`,
over every input, returns with it. -/
def Proved : fictionet_engine_http2.Input → Prop
  | .SendHeaders .. => False
  | _ => True

/-- Every proved input the Rust engine takes, both sides, over the
whole-state relation, with no other hypothesis on the input. -/
theorem proved_steps (bytes : B → List UInt8) (i : fictionet_engine_http2.Input)
    (hi : Proved i) : StepRefines bytes i := by
  cases i with
  | SendHeaders _ _ _ _ => exact hi.elim
  | Tick ms => exact tick_steps bytes ms
  | RttEstimate ms => exact rtt_steps bytes ms
  | SettingsTimeout => exact settings_timeout_steps bytes
  | DrainWire => exact drain_wire_steps bytes
  | DrainEvent => exact drain_event_steps bytes
  | DrainFields => exact drain_fields_steps bytes
  | DecoderError e => exact decoder_error_steps bytes e
  | CompressionFailure => exact compression_failure_steps bytes
  | Ping d => exact ping_steps bytes d
  | EndStream id => exact end_steps bytes id
  | Closed id => exact closed_steps bytes id
  | TunnelConnected id => exact tunnel_steps bytes id

#print axioms proved_steps

end Http2EnginePing
