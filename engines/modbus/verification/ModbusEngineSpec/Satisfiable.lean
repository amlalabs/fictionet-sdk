import ModbusEngineSpec.Capacity

/-! # A Modbus TCP engine that meets every obligation at once

`satisfiable` shows that `EngineObligations c (engine c)` holds for every
configuration `c`: one engine meets the start, step, identifier, internal
step, progress, reading and writing obligations together, so the spec's
obligations can all hold at the same time. `driver_exists` adds the
interface obligation `Interface.Engine.Driver` on every connection, for
every engine, and `obligations_satisfiable` states all of them together.

The engine is a plain Lean model, not the Rust. Its state is the spec's
`State` together with an agenda of the engine's own pending work:

* `Work` names one piece of internal work: queue a ready reply, answer a
  waiting request whose processing fails, retry a transaction, or continue
  an identification stream.
* `Cand` says when that work is due. The agenda holds exactly the due work,
  oldest first (`refresh` keeps the old order and appends new work).
* `internal` offers the agenda's head. Taking it does the work, so it leaves
  the agenda (`served`), and every other item moves forward.
* `step` takes any transition the spec allows for the input. Every
  transition is allowed, including the environment's choices, so progress
  is shown for whatever the spec permits.

Progress (`progress`) follows from two descents. Due work moves forward in
the agenda each time the driver takes the offered step (`agenda_live`). A
queued ADU moves forward in the FIFO output queue at each drain, because a
step keeps the queue's old ADUs in order and appends new ones at the end
(`Reach.TcpShape`, `tcp_live`). Room for each internal step comes from the
places admitted work holds (`Reach.room_of_slot`, `Reach.room_of_pending`,
`Reach.room_of_stream`).

The runs at the end show the obligations are not vacuous: concrete runs in
which this engine sends a queued request, retries one, hands a ready reply to
TCP, answers a failing request, and continues an identification stream, and
in which every driver delivers an arriving request (`run_driver`). -/

namespace Spec.Satisfiable

open Spec Spec.Interface Spec.Reach Modbus.Interface
open scoped Modbus

noncomputable section

attribute [local instance 10] Classical.propDecidable

/-! ## The engine -/

/-- One piece of the engine's own work, named by the key of the
transaction it serves. -/
inductive Work where
  | reply (key : Nat)
  | error (key : Nat)
  | retry (key : Nat)
  | stream (key : Nat)
  deriving DecidableEq

/-- Processing fails for a waiting request: the function is inapplicable,
or an address or value check fails [APP 4.5, 7]. -/
def Bad (s : State) (q : Request) : Prop :=
  ¬(s.wrongStateFor q.functionCode = false ∧ AddressOk s.data q ∧ ValueOk s.data q)

/-- When a piece of work is due. -/
def Cand (c : Config) (s : State) : Work → Prop
  | .reply k => ∃ x ∈ s.slots, x.key = k ∧ (∃ r, x.phase = .ready r) ∧
      ¬∃ conn a, TcpOutput.response (some k) conn a ∈ s.tcp
  | .error k => ∃ x ∈ s.slots, x.key = k ∧ ∃ q, x.phase = .executing q ∧ Bad s q
  | .retry k => ∃ p ∈ s.pending, p.key = k ∧ p.phase = .retryReady
  | .stream k => ∃ st ∈ s.streams, st.key = k ∧ st.pending = false ∧
      s.pending.length < c.clientLimit

def candB (c : Config) (s : State) (w : Work) : Bool :=
  @decide (Cand c s w) (Classical.propDecidable _)

theorem candB_iff {c : Config} {s : State} {w : Work} : candB c s w = true ↔ Cand c s w := by
  simp [candB]

/-- Every piece of work the state could have due. -/
def works (s : State) : List Work :=
  s.slots.map (fun x => .reply x.key) ++ s.slots.map (fun x => .error x.key) ++
    s.pending.map (fun p => .retry p.key) ++ s.streams.map (fun st => .stream st.key)

/-- The agenda after a step: the old due work in its old order, then the
newly due work. -/
def refresh (c : Config) (ag : List Work) (t : State) : List Work :=
  let kept := ag.filter (candB c t)
  kept ++ (works t).filter (fun w => candB c t w && !kept.contains w)

/-- An identifier no transaction on the connection uses: the smallest of
0..16. At most 16 transactions are outstanding [TCP 4.4.1.2]. -/
def freeTid (s : State) (conn : Nat) : Fin 65536 :=
  let n := ((List.range 17).find? (fun i =>
    s.pending.all (fun p => !(p.connection == conn && p.tid.val == i)))).getD 0
  ⟨n % 65536, Nat.mod_lt _ (by decide)⟩

/-- The exception for a failing request: 01 when the function is
inapplicable, else 02 for an address error, else 03 [APP 4.5, 7]. -/
def errCode (s : State) (q : Request) : Byte :=
  @ite _ (s.wrongStateFor q.functionCode = true) (instDecidableEqBool _ _) 1
    (@ite _ (AddressOk s.data q) (Classical.propDecidable _) 3 2)

/-- The input that does a piece of work. -/
def inputOf (s : State) : Work → Input
  | .reply k => .queueResponse k
  | .error k => .processError k
      (match (s.slots.find? (fun x => x.key == k)).map Slot.phase with
        | some (.executing q) => errCode s q
        | _ => 0)
  | .retry k => .retry k (((s.pending.find? (fun p => p.key == k)).map Pending.tid).getD 0)
  | .stream k => .continueStream k
      (((s.streams.find? (fun st => st.key == k)).map (fun st => freeTid s st.connection)).getD 0)

/-- Some transition the spec allows for the input, when there is one. -/
def pick (c : Config) (s : State) (i : Input) : Observation × State :=
  if h : Enabled c s i then (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (.none, s)

theorem pick_spec {c : Config} {s : State} {i : Input} (h : Enabled c s i) :
    Transition c s i (pick c s i).1 (pick c s i).2 := by
  rw [pick, dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- The engine. -/
def engine (c : Config) : Engine (State × List Work) where
  start data := (initial data, [])
  step x i := ((pick c x.1 i).1, ((pick c x.1 i).2, refresh c x.2 (pick c x.1 i).2))
  view x := x.1
  freshTid x conn := freeTid x.1 conn
  internal x := x.2.head?.map (inputOf x.1)
  indication a := envelopeOf a (indicationOf a.pdu)
  response x conn a := responseWith x.1 conn a
  encode out := if h : ∃ w, OutboundBytes out w then some (Classical.choose h) else none

/-! ## Facts about the engine's choices -/

theorem find_key {α : Type} (key : α → Nat) {l : List α} (hn : (l.map key).Nodup)
    {x : α} (hx : x ∈ l) {k : Nat} (hk : key x = k) : l.find? (fun y => key y == k) = some x := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨x, hx, by simp [hk]⟩ : (l.find? (fun y => key y == k)).isSome)
  have hyk : key y = k := by simpa using List.find?_some hy
  rw [hy, List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some hy) hx (hyk.trans hk.symm)]

theorem freeTid_spec {s : State} (conn : Nat) (hl : s.pending.length ≤ 16) :
    FreeTid s conn (freeTid s conn) := by
  let P : Nat → Bool := fun i => s.pending.all (fun p => !(p.connection == conn && p.tid.val == i))
  have ex : ∃ i ∈ List.range 17, P i = true := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have cover : ∀ i ∈ List.range 17, i ∈ s.pending.map (fun p => p.tid.val) := by
      intro i hi
      have := hno i hi
      simp only [P, Bool.not_eq_true, List.all_eq_false] at this
      obtain ⟨p, hp, hpi⟩ := this
      simp at hpi
      exact List.mem_map.mpr ⟨p, hp, hpi.2⟩
    have := length_le_of_subset _ _ List.nodup_range cover
    simp at this
    omega
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ex : ((List.range 17).find? P).isSome)
  have hlt : i < 17 := List.mem_range.mp (List.mem_of_find?_eq_some hi)
  have hP : P i = true := List.find?_some hi
  have val : (freeTid s conn).val = i := by
    show (((List.range 17).find? P).getD 0) % 65536 = i
    rw [hi]; simp; omega
  intro p hp hc _ e
  have := List.all_eq_true.mp hP p hp
  simp [hc] at this
  exact this (by rw [e, val])

/-- The place each due piece of work needs is free, and its input is an
enabled internal step. -/
theorem cand_enabled {c : Config} {s : State} (h : Inv c s) {w : Work} (hw : Cand c s w) :
    (inputOf s w).isInternal = true ∧ Enabled c s (inputOf s w) := by
  cases w with
  | reply k =>
    obtain ⟨x, hx, rfl, ⟨r, hr⟩, nq⟩ := hw
    exact ⟨rfl, _, _, Transition.queueResponse s x r hx hr (h.slotOpen x hx) nq
      (room_of_slot h hx nq)⟩
  | error k =>
    obtain ⟨x, hx, rfl, q, hq, bad⟩ := hw
    have hf := find_key Slot.key h.slotKeys hx rfl
    have waiting : Waiting s x q := ⟨hx, hq, h.slotOpen x hx⟩
    refine ⟨rfl, ?_⟩
    simp only [inputOf, hf, Option.map_some, hq]
    unfold errCode
    by_cases wrong : s.wrongStateFor q.functionCode = true
    · rw [ite_eq_left wrong]
      exact ⟨_, _, Transition.stateError s x q waiting wrong⟩
    · have stateOk : s.wrongStateFor q.functionCode = false := by simpa using wrong
      rw [ite_eq_right wrong]
      by_cases addr : AddressOk s.data q
      · rw [ite_eq_left addr]
        have value : ¬ValueOk s.data q := fun v => bad ⟨stateOk, addr, v⟩
        exact ⟨_, _, Transition.valueError s x q waiting value addr stateOk⟩
      · rw [ite_eq_right addr]
        exact ⟨_, _, Transition.addressError s x q waiting addr stateOk⟩
  | retry k =>
    obtain ⟨p, hp, rfl, ready⟩ := hw
    have hf := find_key Pending.key h.pendingKeys hp rfl
    refine ⟨rfl, ?_⟩
    simp only [inputOf, hf, Option.map_some, Option.getD_some]
    exact ⟨_, _, Transition.retry s p p.tid hp ready (h.pendingOpen p hp) (h.tids p hp)
      (room_of_pending h hp (by rw [ready]; decide))⟩
  | stream k =>
    obtain ⟨st, hst, rfl, idle, room⟩ := hw
    have hf := find_key StreamSession.key h.streamKeys hst rfl
    refine ⟨rfl, ?_⟩
    simp only [inputOf, hf, Option.map_some, Option.getD_some]
    have limit := c.limits.2.1
    exact ⟨_, _, Transition.continueStream s st _ hst idle (h.streamOpen st hst)
      ⟨room, room_of_stream h hst idle⟩ (freeTid_spec _ (by have := h.clients; omega))⟩


theorem served_reply {c : Config} {s t : State} {i : Input} {o : Observation} {k : Nat}
    (ht : Transition c s i o t) (hi : i = .queueResponse k) :
    ∃ conn a, TcpOutput.response (some k) conn a ∈ t.tcp := by
  cases ht <;> cases hi
  exact ⟨_, _, List.mem_append_right _ (List.mem_singleton_self _)⟩

theorem served_error {c : Config} {s t : State} {i : Input} {o : Observation} {k : Nat}
    {code : Byte} (ht : Transition c s i o t) (hi : i = .processError k code)
    {x0 : Slot} (hx0 : x0 ∈ s.slots) (hk0 : x0.key = k) {q0 : Request}
    (hq0 : x0.phase = .executing q0) :
    ∀ x ∈ t.slots, x.key = k → ∃ r, x.phase = .ready r := by
  cases ht <;> cases hi
  case staleError stale => exact absurd hq0 (stale x0 hx0 hk0 q0)
  all_goals
    intro x hx hk
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    split
    · exact ⟨_, rfl⟩
    · rename_i ne; simp [ne] at hk

theorem served_retry {c : Config} {s t : State} {i : Input} {o : Observation} {k : Nat}
    {tid : Fin 65536} (ht : Transition c s i o t) (hi : i = .retry k tid) :
    ∀ p ∈ t.pending, p.key = k → p.phase = .queued := by
  cases ht <;> cases hi
  intro p hp hk
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hp
  split
  · rfl
  · rename_i ne; simp [ne] at hk

theorem served_stream {c : Config} {s t : State} {i : Input} {o : Observation} {k : Nat}
    {tid : Fin 65536} (ht : Transition c s i o t) (hi : i = .continueStream k tid) :
    ∀ st ∈ t.streams, st.key = k → st.pending = true := by
  cases ht <;> cases hi
  intro st hst hk
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hst
  split
  · rfl
  · rename_i ne; simp [ne] at hk

/-- Doing a piece of work makes it no longer due. -/
theorem served {c : Config} {s t : State} {o : Observation} {w : Work} (hw : Cand c s w)
    (ht : Transition c s (inputOf s w) o t) : ¬Cand c t w := by
  cases w with
  | reply k =>
    rintro ⟨-, -, -, -, nq⟩
    exact nq (served_reply ht rfl)
  | error k =>
    obtain ⟨x0, hx0, hk0, q0, hq0, -⟩ := hw
    rintro ⟨x, hx, hk, q, hq, -⟩
    obtain ⟨r, hr⟩ := served_error ht rfl hx0 hk0 hq0 x hx hk
    rw [hr] at hq; cases hq
  | retry k =>
    rintro ⟨p, hp, hk, hph⟩
    rw [served_retry ht rfl p hp hk] at hph; cases hph
  | stream k =>
    rintro ⟨st, hst, hk, idle, -⟩
    rw [served_stream ht rfl st hst hk] at idle; cases idle


/-! ## Reachable engine states -/

theorem cand_works {c : Config} {t : State} {w : Work} (hw : Cand c t w) : w ∈ works t := by
  unfold works
  cases w with
  | reply k =>
    obtain ⟨x, hx, rfl, -⟩ := hw
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
  | error k =>
    obtain ⟨x, hx, rfl, -⟩ := hw
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
  | retry k =>
    obtain ⟨p, hp, rfl, -⟩ := hw
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  | stream k =>
    obtain ⟨st, hst, rfl, -⟩ := hw
    exact List.mem_append_right _ (List.mem_map.mpr ⟨st, hst, rfl⟩)

/-- The agenda holds exactly the due work. -/
theorem refresh_mem {c : Config} {ag : List Work} {t : State} {w : Work} :
    w ∈ refresh c ag t ↔ Cand c t w := by
  unfold refresh
  simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, candB_iff, Bool.not_eq_true',
    ]
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h, -⟩) <;> exact h
  · intro h
    by_cases hk : w ∈ ag.filter (candB c t)
    · exact Or.inl ⟨(List.mem_filter.mp hk).1, h⟩
    · exact Or.inr ⟨cand_works h, h, Bool.eq_false_iff.mpr (fun hc => hk (List.contains_iff_mem.mp hc))⟩

/-- What every reachable engine state satisfies. -/
def Good (c : Config) (x : State × List Work) : Prop :=
  Inv c x.1 ∧ ∀ w, w ∈ x.2 ↔ Cand c x.1 w

theorem reach_good {c : Config} {x : State × List Work} (h : (engine c).Reachable c x) :
    Good c x := by
  induction h with
  | start data _ =>
    refine ⟨inv_initial c data, fun w => ?_⟩
    show w ∈ ([] : List Work) ↔ Cand c (initial data) w
    cases w <;> simp [Cand, initial]
  | step x i _ hi ih =>
    exact ⟨inv_step (pick_spec hi) ih.1, fun w => refresh_mem⟩

/-! ## Two descents -/

theorem descent (f : Nat → Nat) (n0 : Nat) (mono : ∀ m, n0 ≤ m → f (m + 1) ≤ f m)
    (often : ∀ m, n0 ≤ m → ∃ m', m ≤ m' ∧ f (m' + 1) < f m') : False := by
  have chain : ∀ m, n0 ≤ m → ∀ k, f (m + k) ≤ f m := by
    intro m hm k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact (mono (m + k) (by omega)).trans ih
  have key : ∀ v m, n0 ≤ m → f m ≤ v → False := by
    intro v
    induction v with
    | zero =>
      intro m hm hv
      obtain ⟨m', hm', hlt⟩ := often m hm
      have := chain m hm (m' - m)
      rw [show m + (m' - m) = m' by omega] at this
      omega
    | succ v ih =>
      intro m hm hv
      obtain ⟨m', hm', hlt⟩ := often m hm
      have := chain m hm (m' - m)
      rw [show m + (m' - m) = m' by omega] at this
      exact ih (m' + 1) (by omega) (by omega)
  exact key (f n0) n0 (Nat.le_refl _) (Nat.le_refl _)

theorem idxOf_filter_le {w : Work} (p : Work → Bool) :
    ∀ (l : List Work), w ∈ l.filter p → (l.filter p).idxOf w ≤ l.idxOf w
  | [], h => by simp at h
  | a :: l, h => by
    by_cases pa : p a = true
    · rw [List.filter_cons_of_pos pa] at h ⊢
      by_cases e : a = w
      · subst e; simp
      · rw [List.idxOf_cons_ne _ e, List.idxOf_cons_ne _ e]
        have : w ∈ l.filter p := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm e
          · exact h
        exact Nat.succ_le_succ (idxOf_filter_le p l this)
    · rw [List.filter_cons_of_neg pa] at h ⊢
      have e : a ≠ w := fun e => pa (e ▸ (List.mem_filter.mp h).2)
      rw [List.idxOf_cons_ne _ e]
      exact Nat.le_succ_of_le (idxOf_filter_le p l h)

theorem findIdx_append_of_mem {P : TcpOutput → Bool} {l e : List TcpOutput}
    (h : ∃ x ∈ l, P x = true) : (l ++ e).findIdx P = l.findIdx P := by
  rw [List.findIdx_append, ite_eq_left (List.findIdx_lt_length_of_exists h)]

theorem findIdx_sublist_le {P : TcpOutput → Bool} {l L : List TcpOutput} (hs : l.Sublist L)
    (hx : ∃ x ∈ l, P x = true) (huniq : L.countP P ≤ 1) : l.findIdx P ≤ L.findIdx P := by
  induction hs with
  | slnil => exact Nat.le_refl _
  | cons a hs ih =>
    rw [List.findIdx_cons]
    by_cases pa : P a = true
    · exfalso
      rw [List.countP_cons, ite_eq_left pa] at huniq
      obtain ⟨x, hx, px⟩ := hx
      have : 0 < List.countP P _ := List.countP_pos_iff.mpr ⟨x, hs.subset hx, px⟩
      omega
    · rw [ite_eq_right pa]
      rw [List.countP_cons, ite_eq_right pa] at huniq
      exact Nat.le_succ_of_le (ih hx (by omega))
  | cons_cons a hs ih =>
    rw [List.findIdx_cons, List.findIdx_cons]
    by_cases pa : P a = true
    · rw [ite_eq_left pa, ite_eq_left pa]
    · rw [ite_eq_right pa, ite_eq_right pa]
      rw [List.countP_cons, ite_eq_right pa] at huniq
      obtain ⟨x, hx, px⟩ := hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd px pa
      · exact Nat.succ_le_succ (ih ⟨x, hx', px⟩ (by omega))

/-- A slot reply with the given key. -/
def isRsp (k : Nat) : TcpOutput → Bool
  | .response (some k') _ _ => k' == k
  | _ => false

theorem countP_req (k : Nat) :
    ∀ {L : List TcpOutput}, (L.filterMap reqKey).Nodup → L.countP (TcpOutput.forRequest k) ≤ 1
  | [], _ => by simp
  | a :: L, h => by
    rw [List.countP_cons]
    have ih := countP_req k (L := L)
    cases a with
    | request k' att cn r adu =>
      simp only [List.filterMap_cons, reqKey, List.nodup_cons] at h
      by_cases e : k' = k
      · subst e
        have zero : L.countP (TcpOutput.forRequest k') = 0 := List.countP_eq_zero.mpr (by
          intro y hy py
          cases y with
          | request k'' a'' c'' r'' d'' =>
            simp [TcpOutput.forRequest] at py
            subst py
            exact h.1 (List.mem_filterMap.mpr ⟨_, hy, rfl⟩)
          | response => simp [TcpOutput.forRequest] at py)
        rw [zero]; split <;> omega
      · simp [TcpOutput.forRequest, e]; exact ih h.2
    | response slot cn adu =>
      simp only [List.filterMap_cons, reqKey] at h
      simp [TcpOutput.forRequest]; exact ih h

theorem countP_rsp (k : Nat) :
    ∀ {L : List TcpOutput}, (L.filterMap rspKey).Nodup → L.countP (isRsp k) ≤ 1
  | [], _ => by simp
  | a :: L, h => by
    rw [List.countP_cons]
    have ih := countP_rsp k (L := L)
    cases a with
    | request k' att cn r adu =>
      simp only [List.filterMap_cons, rspKey] at h
      simp [isRsp]; exact ih h
    | response slot cn adu =>
      cases slot with
      | none =>
        simp only [List.filterMap_cons, rspKey] at h
        simp [isRsp]; exact ih h
      | some k' =>
        simp only [List.filterMap_cons, rspKey, List.nodup_cons] at h
        by_cases e : k' = k
        · subst e
          have zero : L.countP (isRsp k') = 0 := List.countP_eq_zero.mpr (by
            intro y hy py
            cases y with
            | request => simp [isRsp] at py
            | response slot'' c'' d'' =>
              cases slot'' with
              | none => simp [isRsp] at py
              | some k'' =>
                simp [isRsp] at py
                subst py
                exact h.1 (List.mem_filterMap.mpr ⟨_, hy, rfl⟩))
          rw [zero]; split <;> omega
        · simp [isRsp, e]; exact ih h.2

theorem tcp_of_drain {c : Config} {s t : State} {i : Input} {o : Observation}
    (h : Transition c s i o t) (hi : i = .drainTcp) : t.tcp = s.tcp.tail := by
  cases h <;> cases hi
  exact drainTcp_tcp _

section Trace

variable {c : Config} {data : DataModel} {states : Nat → State × List Work} {inputs : Nat → Input}

theorem trace_good (ht : (engine c).Trace c data states inputs) (n : Nat) : Good c (states n) := by
  apply reach_good
  induction n with
  | zero => rw [ht.start]; exact .start data ht.wellFormed
  | succ n ih => rw [ht.step n]; exact .step _ _ ih (ht.enabled n)

theorem trace_trans (ht : (engine c).Trace c data states inputs) (n : Nat) :
    Transition c (states n).1 (inputs n) (pick c (states n).1 (inputs n)).1 (states (n + 1)).1 := by
  rw [ht.step n]; exact pick_spec (ht.enabled n)

theorem trace_agenda (ht : (engine c).Trace c data states inputs) (n : Nat) :
    (states (n + 1)).2 = refresh c (states n).2 (states (n + 1)).1 := by
  rw [ht.step n]; rfl

/-- Work that stays due is eventually done: the driver takes the offered
step infinitely often, and each time due work moves forward in the agenda. -/
theorem agenda_live (ht : (engine c).Trace c data states inputs)
    (hf : (engine c).InternalFair states inputs) (w : Work) (n0 : Nat)
    (hcand : ∀ m, n0 ≤ m → Cand c (states m).1 w) : False := by
  have mem : ∀ m, n0 ≤ m → w ∈ (states m).2 := fun m hm =>
    ((trace_good ht m).2 w).mpr (hcand m hm)
  apply descent (fun m => (states m).2.idxOf w) n0
  · intro m hm
    show ((states (m + 1)).2).idxOf w ≤ ((states m).2).idxOf w
    have hk : w ∈ (states m).2.filter (candB c (states (m + 1)).1) :=
      List.mem_filter.mpr ⟨mem m hm, candB_iff.mpr (hcand (m + 1) (by omega))⟩
    rw [trace_agenda ht m]
    unfold refresh
    rw [List.idxOf_append_of_mem hk]
    exact idxOf_filter_le _ _ hk
  · intro m hm
    obtain ⟨m', hm', hint⟩ := hf m
    have wm := mem m' (by omega)
    obtain ⟨h0, rest, hag⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem wm)
    have hinput : inputs m' = inputOf (states m').1 h0 := by
      rcases hint with hn | hs
      · simp [engine, hag] at hn
      · simp [engine, hag] at hs; exact hs.symm
    refine ⟨m', hm', ?_⟩
    have tr := trace_trans ht m'
    rw [hinput] at tr
    have h0cand : Cand c (states m').1 h0 :=
      ((trace_good ht m').2 h0).mp (by rw [hag]; exact List.mem_cons_self)
    have gone := served h0cand tr
    by_cases e : h0 = w
    · subst e; exact absurd (hcand (m' + 1) (by omega)) gone
    · show ((states (m' + 1)).2).idxOf w < ((states m').2).idxOf w
      have wrest : w ∈ rest := by
        rw [hag] at wm
        rcases List.mem_cons.mp wm with h | h
        · exact absurd h.symm e
        · exact h
      have hk : w ∈ rest.filter (candB c (states (m' + 1)).1) :=
        List.mem_filter.mpr ⟨wrest, candB_iff.mpr (hcand (m' + 1) (by omega))⟩
      have drop : ¬candB c (states (m' + 1)).1 h0 = true := fun hb => gone (candB_iff.mp hb)
      rw [trace_agenda ht m', hag]
      unfold refresh
      rw [List.filter_cons_of_neg drop, List.idxOf_append_of_mem hk, List.idxOf_cons_ne _ e]
      exact Nat.lt_succ_of_le (idxOf_filter_le _ _ hk)

/-- An ADU that stays queued is eventually handed to TCP: drains happen
while the queue is not empty, and each one moves it forward. -/
theorem tcp_live (ht : (engine c).Trace c data states inputs)
    (hcons : ConsumersFair (fun n => (states n).1) inputs) (P : TcpOutput → Bool) (n0 : Nat)
    (hin : ∀ m, n0 ≤ m → ∃ x ∈ (states m).1.tcp, P x = true ∧ ¬Gone (states (m + 1)).1 x)
    (huniq : ∀ m, n0 ≤ m → (states m).1.tcp.countP P ≤ 1) : False := by
  apply descent (fun m => (states m).1.tcp.findIdx P) n0
  · intro m hm
    obtain ⟨x, hx, px, hng⟩ := hin m hm
    obtain ⟨l, extra, hsub, htcp, -, hkeep⟩ :=
      (step_facts (trace_trans ht m) (trace_good ht m).1).2.1
    have xl := hkeep x hx hng
    show (states (m + 1)).1.tcp.findIdx P ≤ (states m).1.tcp.findIdx P
    rw [htcp, findIdx_append_of_mem ⟨x, xl, px⟩]
    exact findIdx_sublist_le hsub ⟨x, xl, px⟩ (huniq m hm)
  · intro m hm
    obtain ⟨m', hm', hd⟩ := hcons.1 m
    obtain ⟨x, hx, px, hng⟩ := hin m' (by omega)
    have drain : inputs m' = .drainTcp := by
      rcases hd with h | h
      · simp [h] at hx
      · exact h
    refine ⟨m', hm', ?_⟩
    have tr := trace_trans ht m'
    obtain ⟨l, extra, -, htcp, -, hkeep⟩ :=
      (step_facts tr (trace_good ht m').1).2.1
    rw [drain] at tr
    have tail : (states (m' + 1)).1.tcp = (states m').1.tcp.tail := by
      exact tcp_of_drain tr rfl
    have xl := hkeep x hx hng
    have xt : x ∈ (states m').1.tcp.tail := by
      rw [← tail, htcp]; exact List.mem_append_left _ xl
    show (states (m' + 1)).1.tcp.findIdx P < (states m').1.tcp.findIdx P
    rw [tail]
    have huniq' := huniq m' (by omega)
    cases hq : (states m').1.tcp with
    | nil => simp [hq] at hx
    | cons a rest =>
      rw [hq] at xt huniq'
      simp only [List.tail_cons] at xt ⊢
      rw [List.findIdx_cons]
      by_cases pa : P a = true
      · exfalso
        rw [List.countP_cons, ite_eq_left pa] at huniq'
        have : 0 < rest.countP P := List.countP_pos_iff.mpr ⟨x, xt, px⟩
        omega
      · rw [ite_eq_right pa]; exact Nat.lt_succ_self _

/-! ## Progress, clause by clause -/

theorem progress_send (ht : (engine c).Trace c data states inputs)
    (hcons : ConsumersFair (fun n => (states n).1) inputs)
    (hf : (engine c).InternalFair states inputs) (n : Nat) (p : Pending)
    (_hp : p ∈ (states n).1.pending) (hph : p.phase = .queued ∨ p.phase = .retryReady) :
    ∃ m, n < m ∧ ¬∃ p' ∈ (states m).1.pending, p'.key = p.key ∧ p'.phase = p.phase := by
  by_contra H
  replace H : ∀ m, n < m → ∃ p' ∈ (states m).1.pending, p'.key = p.key ∧ p'.phase = p.phase :=
    fun m hm => by by_contra hc; exact H ⟨m, hm, hc⟩
  rcases hph with hq | hr
  · -- a queued request is handed to TCP [TCP 4.4.1.1]
    apply tcp_live ht hcons (TcpOutput.forRequest p.key) (n + 1)
    · intro m hm
      obtain ⟨p', hp', hk, hq'⟩ := H m (by omega)
      rw [hq] at hq'
      obtain ⟨r, adu, hx⟩ := (trace_good ht m).1.reqQueued p' hp' hq'
      refine ⟨_, hx, by simp [TcpOutput.forRequest, hk], ?_⟩
      obtain ⟨p'', hp'', hk'', hq''⟩ := H (m + 1) (by omega)
      rw [hq] at hq''
      exact fun hg => hg ⟨p'', hp'', hk''.trans hk.symm, hq''⟩
    · intro m _; exact countP_req _ (trace_good ht m).1.reqKeys
  · -- a transaction ready to retry is retried [TCP 4.4.1.1]
    apply agenda_live ht hf (.retry p.key) (n + 1)
    intro m hm
    obtain ⟨p', hp', hk, hr'⟩ := H m (by omega)
    exact ⟨p', hp', hk, hr'.trans hr⟩

theorem progress_reply (ht : (engine c).Trace c data states inputs)
    (hcons : ConsumersFair (fun n => (states n).1) inputs)
    (hf : (engine c).InternalFair states inputs) (n : Nat) (slot : Slot) (r : Response)
    (hs : slot ∈ (states n).1.slots) (hr : slot.phase = .ready r) :
    ∃ m, n < m ∧ ¬∃ slot' ∈ (states m).1.slots, slot'.key = slot.key := by
  by_contra H
  replace H : ∀ m, n < m → ∃ slot' ∈ (states m).1.slots, slot'.key = slot.key :=
    fun m hm => by by_contra hc; exact H ⟨m, hm, hc⟩
  have ready : ∀ m, n ≤ m → ∃ y ∈ (states m).1.slots, y.key = slot.key ∧
      ∃ r, y.phase = .ready r := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨slot, hs, rfl, r, hr⟩
    | succ m hm ih =>
      obtain ⟨y, hy, hyk, r', hyr⟩ := ih
      obtain ⟨y', hy', hy'k⟩ := H (m + 1) (by omega)
      have inv := (trace_good ht m).1
      rcases (step_facts (trace_trans ht m) inv).2.2 y' hy' with old | fresh | ⟨z, hz, hzk, q, hzq⟩
      · have := slot_unique inv old hy (hy'k.trans hyk.symm)
        subst this
        exact ⟨y', hy', hy'k, r', hyr⟩
      · have := inv.slotFresh y hy
        omega
      · have := slot_unique inv hz hy (hzk.trans (hy'k.trans hyk.symm))
        subst this
        rw [hyr] at hzq
        cases hzq
  by_cases A : ∃ m0, n < m0 ∧ ∃ conn a, TcpOutput.response (some slot.key) conn a ∈ (states m0).1.tcp
  · -- the reply is queued: it is handed to TCP [TCP 4.4.2.5]
    obtain ⟨m0, hm0, hA⟩ := A
    have stays : ∀ m, m0 ≤ m →
        ∃ conn a, TcpOutput.response (some slot.key) conn a ∈ (states m).1.tcp := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact hA
      | succ m hm ih =>
        obtain ⟨conn, a, hx⟩ := ih
        obtain ⟨l, extra, -, htcp, -, hkeep⟩ :=
          (step_facts (trace_trans ht m) (trace_good ht m).1).2.1
        obtain ⟨y', hy', hy'k⟩ := H (m + 1) (by omega)
        have := hkeep _ hx (fun hg => hg ⟨y', hy', hy'k⟩)
        exact ⟨conn, a, by rw [htcp]; exact List.mem_append_left _ this⟩
    apply tcp_live ht hcons (isRsp slot.key) m0
    · intro m hm
      obtain ⟨conn, a, hx⟩ := stays m hm
      obtain ⟨y', hy', hy'k⟩ := H (m + 1) (by omega)
      exact ⟨_, hx, by simp [isRsp], fun hg => hg ⟨y', hy', hy'k⟩⟩
    · intro m _; exact countP_rsp _ (trace_good ht m).1.rspKeys
  · -- the reply is not queued: the engine queues it
    simp only [not_exists, not_and] at A
    apply agenda_live ht hf (.reply slot.key) (n + 1)
    intro m hm
    obtain ⟨y, hy, hyk, r', hyr⟩ := ready m (by omega)
    exact ⟨y, hy, hyk, ⟨r', hyr⟩, fun ⟨conn, a, hx⟩ => A m (by omega) conn a hx⟩

theorem progress_stream (ht : (engine c).Trace c data states inputs)
    (hf : (engine c).InternalFair states inputs) (n : Nat) (st : StreamSession)
    (hroom : ∃ after, n ≤ after ∧ ∀ m, after ≤ m → (states m).1.pending.length < c.clientLimit) :
    ∃ m, n < m ∧ ¬∃ st' ∈ (states m).1.streams, st'.key = st.key ∧ st'.pending = false := by
  by_contra H
  replace H : ∀ m, n < m → ∃ st' ∈ (states m).1.streams, st'.key = st.key ∧ st'.pending = false :=
    fun m hm => by by_contra hc; exact H ⟨m, hm, hc⟩
  obtain ⟨after, -, room⟩ := hroom
  apply agenda_live ht hf (.stream st.key) (max after (n + 1))
  intro m hm
  obtain ⟨st', hst', hk, idle⟩ := H m (by omega)
  exact ⟨st', hst', hk, idle, room m (by omega)⟩

theorem progress_error (ht : (engine c).Trace c data states inputs)
    (hf : (engine c).InternalFair states inputs) (n : Nat) (slot : Slot) (q : Request) :
    ∃ m, n < m ∧ (¬Waiting (states m).1 slot q ∨
      ((states m).1.wrongStateFor q.functionCode = false ∧
        AddressOk (states m).1.data q ∧ ValueOk (states m).1.data q)) := by
  by_contra H
  replace H : ∀ m, n < m → Waiting (states m).1 slot q ∧ Bad (states m).1 q := fun m hm => by
    by_contra hc
    apply H ⟨m, hm, ?_⟩
    by_cases w : Waiting (states m).1 slot q
    · exact Or.inr (by by_contra g; exact hc ⟨w, g⟩)
    · exact Or.inl w
  apply agenda_live ht hf (.error slot.key) (n + 1)
  intro m hm
  obtain ⟨waiting, bad⟩ := H m (by omega)
  exact ⟨slot, waiting.1, rfl, q, waiting.2.1, bad⟩

/-- Under fair queue consumers and a fair driver, every queued request,
ready reply, idle stream with room and failing request progresses
[TCP 4.4.1 figures 11-13, 4.4.2 figures 15-17]. -/
theorem progress (ht : (engine c).Trace c data states inputs)
    (hcons : ConsumersFair (fun n => (states n).1) inputs)
    (hf : (engine c).InternalFair states inputs) : Progress c (fun n => (states n).1) :=
  ⟨fun n p hp hph => progress_send ht hcons hf n p hp hph,
    fun n slot r hs hr => progress_reply ht hcons hf n slot r hs hr,
    fun n st _ _ hroom => progress_stream ht hf n st hroom,
    fun n slot q _ => progress_error ht hf n slot q⟩

end Trace

/-! ## The layer below: a driver for every engine

`Interface.Engine.Driver` is what a connection's driver meets when bytes
arrive. `read_exists` builds one read from any buffer a driver keeps: it
feeds each complete ADU while `ReadRoom` admits it, keeps an incomplete tail,
and stops at backpressure, a frame error or the end of the bytes [TCP 3.1.2,
4.1, 4.3.2]. It holds for every engine, so `driver_exists` gives a driver for
the engine below too. -/

section Driver

variable {σ : Type}

/-- A frame error always has an input the driver may feed. -/
theorem frameErrorInput_exists (conn : Nat) (hd : Header) (role : Role) :
    ∃ i, FrameErrorInput conn hd role i := by
  cases role with
  | server => exact ⟨_, .serverUnusable⟩
  | client => exact ⟨_, .clientDiscard⟩

/-- From an incomplete buffer, a read takes a prefix of the arriving bytes
and stops only at the end of them, at backpressure or at a frame error. -/
theorem read_exists (c : Config) (e : Engine σ) (role : Role) (conn : Nat) :
    ∀ (more : Bytes) (s : σ) (b : RecvBuffer), b.Incomplete →
      ∃ taken rem s' b', more = taken ++ rem ∧ e.Read c role conn s b taken s' b' ∧
        (rem = [] ∨ ¬ReadRoom c role (e.view s') ∨ b' = .stopped) := by
  intro more
  induction more using (measure List.length).wf.induction with
  | h more ih =>
  intro s b hb
  cases b with
  | stopped => exact ⟨[], more, s, .stopped, rfl, .stopped s, Or.inr (Or.inr rfl)⟩
  | bytes b =>
  by_cases room : ReadRoom c role (e.view s)
  swap
  · exact ⟨[], more, s, .bytes b, rfl, .blocked s _ room, Or.inr (Or.inl room)⟩
  have hb : Modbus.decodeFrame b = .needMore := hb
  match hf : Modbus.decodeFrame (b ++ more) with
  | .needMore =>
    exact ⟨more, [], s, .bytes (b ++ more), by simp,
      .needMore s b more [] (b ++ more) room trivial (Or.inr room) (readStream_of_needMore hf),
      Or.inl rfl⟩
  | .error fe =>
    obtain ⟨_, _, _, _, _, _, _, _, -, he⟩ := readStream_of_error hf
    have he' : ∃ hd, readStream (b ++ more) = ([], .error fe hd) := ⟨_, he⟩
    obtain ⟨hd, he'⟩ := he'
    obtain ⟨i, hi⟩ := frameErrorInput_exists conn hd role
    exact ⟨more, [], _, .stopped, by simp,
      .error s b more [] fe hd i room trivial room he' hi, Or.inl rfl⟩
  | .adu a r =>
    obtain ⟨hw, hbm⟩ := decodeFrame_adu hf
    rcases List.append_eq_append_iff.mp hbm with ⟨m1, hm1, hmore⟩ | ⟨c', hbc, -⟩
    · have hne : m1 ≠ [] := by
        rintro rfl
        rw [List.append_nil] at hm1
        have := decodeFrame_encodeAdu a [] hw
        rw [List.append_nil, hm1, hb] at this
        cases this
      have first : e.Read c role conn s (.bytes b) m1 (e.feed role conn s [a]) (.bytes []) := by
        refine .needMore s b m1 [a] [] room ⟨room, trivial⟩ (Or.inl rfl) ?_
        have := readStream_encodeAdu a [] hw
        rw [List.append_nil] at this
        rw [← hm1, this, readStream_of_needMore (bs := []) rfl]
      by_cases room1 : ReadRoom c role (e.view (e.feed role conn s [a]))
      · have shorter : r.length < more.length := by
          have := List.length_pos_of_ne_nil hne
          rw [hmore, List.length_append]
          omega
        obtain ⟨taken, rem, s', b', hsplit, hr, hend⟩ :=
          ih r shorter (e.feed role conn s [a]) (.bytes []) RecvBuffer.incomplete_nil
        exact ⟨m1 ++ taken, rem, s', b', by rw [hmore, hsplit, List.append_assoc],
          first.append hr, hend⟩
      · exact ⟨m1, r, _, _, hmore, first, Or.inr (Or.inl room1)⟩
    · rw [hbc, decodeFrame_encodeAdu a c' hw] at hb
      cases hb

/-- Every engine has a driver that meets `Interface.Engine.Driver` on every
connection. -/
theorem driver_exists (c : Config) (e : Engine σ) (role : Role) (conn : Nat) :
    ∃ read, e.Driver c role conn read := by
  have H : ∀ s buf more, ∃ res : σ × RecvBuffer × Bytes, buf.Incomplete →
      ∃ taken, more = taken ++ res.2.2 ∧ e.Read c role conn s buf taken res.1 res.2.1 ∧
        (res.2.2 = [] ∨ ¬ReadRoom c role (e.view res.1) ∨ res.2.1 = .stopped) := by
    intro s buf more
    by_cases hb : buf.Incomplete
    · obtain ⟨taken, rem, s', b', h1, h2, h3⟩ := read_exists c e role conn more s buf hb
      exact ⟨(s', b', rem), fun _ => ⟨taken, h1, h2, h3⟩⟩
    · exact ⟨(s, buf, more), fun h => absurd h hb⟩
  exact ⟨fun s buf more => Classical.choose (H s buf more),
    fun s buf more hb => Classical.choose_spec (H s buf more) hb⟩

/-- A driver hands a whole arriving ADU to an engine with room for it, and
keeps nothing [TCP 3.1.2]. -/
theorem driver_feeds {c : Config} {e : Engine σ} {role : Role} {conn : Nat}
    {read : σ → RecvBuffer → Bytes → σ × RecvBuffer × Bytes} (hd : e.Driver c role conn read)
    {s : σ} {a : Modbus.Adu} (hw : a.WellFormed) (room : ReadRoom c role (e.view s)) :
    read s (.bytes []) (Modbus.encodeAdu a) = (e.feed role conn s [a], .bytes [], []) := by
  have hs : readStream (Modbus.encodeAdu a) = ([a], .needMore []) := by
    have := readStream_encodeAdu a [] hw
    rw [List.append_nil] at this
    rw [this, readStream_of_needMore (bs := []) rfl]
  have H := hd s (.bytes []) (Modbus.encodeAdu a) RecvBuffer.incomplete_nil
  generalize read s (.bytes []) (Modbus.encodeAdu a) = res at H ⊢
  obtain ⟨s', b', rem⟩ := res
  obtain ⟨taken, hsplit, hr, hend⟩ := H
  dsimp only at hsplit hr hend
  cases hr with
  | blocked _ full => exact absurd room full
  | needMore _ _ adus rest _ _ _ h =>
    rw [List.nil_append] at h
    have hall := readStream_append_needMore h rem
    rw [← hsplit, hs] at hall
    simp only [Prod.mk.injEq] at hall
    have hb := (readStream_bytes h).2
    have hx := hall.1
    rcases adus with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp only [List.flatMap_nil, List.nil_append] at hb
      subst hb
      rcases hend with rfl | full | stop
      · rw [List.append_nil] at hsplit
        rw [← hsplit, hs] at h
        simp at h
      · exact absurd room full
      · cases stop
    · simp only [List.singleton_append, List.cons.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
      subst hb
      have hlen := congrArg List.length hsplit
      simp only [List.length_append] at hlen
      have h1 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h2 : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst h1 h2
      rfl
    · simp at hx
  | error _ _ adus fe hdr i _ _ _ h _ =>
    rw [List.nil_append] at h
    have hall := readStream_append_error h rem
    rw [← hsplit, hs] at hall
    simp at hall

/-- Backpressure: when the first of two arriving ADUs takes the engine's
last room, a driver feeds it and leaves the second in TCP, unread
[TCP 3.1.2, 4.1, 4.3.2]. -/
theorem driver_backpressure {c : Config} {e : Engine σ} {role : Role} {conn : Nat}
    {read : σ → RecvBuffer → Bytes → σ × RecvBuffer × Bytes} (hd : e.Driver c role conn read)
    {s : σ} {a a' : Modbus.Adu} (hw : a.WellFormed) (hw' : a'.WellFormed)
    (room : ReadRoom c role (e.view s)) (full : ¬ReadRoom c role (e.view (e.feed role conn s [a]))) :
    read s (.bytes []) (Modbus.encodeAdu a ++ Modbus.encodeAdu a') =
      (e.feed role conn s [a], .bytes [], Modbus.encodeAdu a') := by
  have hs : readStream (Modbus.encodeAdu a ++ Modbus.encodeAdu a') = ([a, a'], .needMore []) := by
    have := readStream_encodeAdu a' [] hw'
    rw [List.append_nil] at this
    rw [readStream_encodeAdu a _ hw, this, readStream_of_needMore (bs := []) rfl]
  have H := hd s (.bytes []) (Modbus.encodeAdu a ++ Modbus.encodeAdu a') RecvBuffer.incomplete_nil
  generalize read s (.bytes []) (Modbus.encodeAdu a ++ Modbus.encodeAdu a') = res at H ⊢
  obtain ⟨s', b', rem⟩ := res
  obtain ⟨taken, hsplit, hr, hend⟩ := H
  dsimp only at hsplit hr hend
  cases hr with
  | blocked _ full' => exact absurd room full'
  | needMore _ _ adus rest _ admitted tailRoom h =>
    rw [List.nil_append] at h
    have hall := readStream_append_needMore h rem
    rw [← hsplit, hs] at hall
    simp only [Prod.mk.injEq] at hall
    have hb := (readStream_bytes h).2
    have hx := hall.1
    rcases adus with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · simp only [List.flatMap_nil, List.nil_append] at hb
      subst hb
      rcases hend with rfl | full' | stop
      · rw [List.append_nil] at hsplit
        rw [← hsplit, hs] at h
        simp at h
      · exact absurd room full'
      · cases stop
    · simp only [List.singleton_append, List.cons.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      have h1 : rest = [] := tailRoom.resolve_right full
      subst h1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
      subst hb
      rw [List.append_cancel_left hsplit]
    · simp only [List.cons_append, List.cons.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      exact absurd admitted.2.1 full
    · simp at hx
  | error _ _ adus fe hdr i _ _ _ h _ =>
    rw [List.nil_append] at h
    have hall := readStream_append_error h rem
    rw [← hsplit, hs] at hall
    simp at hall

end Driver

/-! ## Every obligation at once -/

/-- One engine meets every field of `EngineObligations`, for every
configuration. -/
theorem satisfiable (c : Config) : EngineObligations c (engine c) where
  start _ _ := rfl
  step _ _ _ hi := pick_spec hi
  freshTid x conn hx := freeTid_spec conn (show x.1.pending.length ≤ 16 by
    have := (reach_good hx).1.clients
    have := c.limits.2.1
    omega)
  internal x i hx hi := by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hi
    have mem : w ∈ x.2 := List.mem_of_mem_head? hw
    exact cand_enabled (reach_good hx).1 (((reach_good hx).2 w).mp mem)
  progress _ _ _ ht hcons hf := progress ht hcons hf
  indication _ ha := indicationWith_sound ha
  response x conn _ ha := responseWith_sound x.1 conn ha
  encodeSound out w he := by
    simp only [engine] at he
    split at he
    · next h =>
      cases he
      exact Classical.choose_spec h
    · cases he
  encodeComplete out hw := by
    simp only [engine]
    split
    · rfl
    · next h => exact absurd hw h

/-- The spec's obligations can all hold at once: the engine's obligations
and, on every connection of either role, the driver's interface obligation
`Interface.Engine.Driver`. -/
theorem obligations_satisfiable (c : Config) :
    ∃ (σ : Type) (e : Engine σ), EngineObligations c e ∧
      ∀ role conn, ∃ read, e.Driver c role conn read :=
  ⟨_, engine c, satisfiable c, driver_exists c (engine c)⟩

/-- Every ADU fed from the wire takes a spec transition. Malformed PDUs
remain in scope; only their MBAP framing is well formed [TCP 3.1.2,
4.4.2.2; APP 4.4, 4.5, 7]. -/
theorem feed_transitions {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) (role : Role) (conn : Nat) (adus : List Modbus.Adu)
    (s : σ) (hs : e.Reachable c s) (hw : ∀ a ∈ adus, a.WellFormed)
    (hr : e.FeedRoom c role conn s adus) :
    Capacity.Steps c (e.view s) (e.view (e.feed role conn s adus)) := by
  induction adus generalizing s with
  | nil => exact .refl
  | cons a rest ih =>
    have en := e.inbound_enabled h role conn s a (hw a List.mem_cons_self) hr.1
    exact (Relation.ReflTransGen.single ⟨_, _, h.step s _ hs en⟩).trans
      (ih _ (.step _ _ hs en) (fun a ha => hw a (List.mem_cons_of_mem _ ha)) hr.2)

/-- Every admitted read refines a finite sequence of engine transitions,
with no decoder premise left to the caller [TCP 4.4.2.2]. -/
theorem read_transitions {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) {role : Role} {conn : Nat} {s s' : σ}
    {b b' : RecvBuffer} {more : Bytes} (hs : e.Reachable c s)
    (hr : e.Read c role conn s b more s' b') :
    Capacity.Steps c (e.view s) (e.view s') := by
  cases hr with
  | stopped => exact .refl
  | blocked => exact .refl
  | needMore _ _ adus _ _ admitted _ hrd =>
    exact feed_transitions h role conn adus s hs (Modbus.Interface.readStream_bytes hrd).1 admitted
  | error _ _ adus _ _ i _ admitted room hrd hi =>
    have hw : ∀ a ∈ adus, a.WellFormed := fun a ha =>
      Modbus.Interface.readStream_wellFormed (by rw [hrd]; exact ha)
    have hf := feed_transitions h role conn adus s hs hw admitted
    cases i with
    | none => exact hf
    | some x =>
      exact hf.tail ⟨_, _, h.step _ _ (e.feed_reachable h role conn adus s hs hw admitted)
        (hi.enabled c _ room x rfl)⟩

/-- The same witness meets the interface, progress, capacity and closing
rules together. Every reachable state obeys the capacity invariant and
retains only open connection rows; closing performs the spec's cleanup
[TCP 4.1, 4.2.1.1-2, 4.3.2, 4.4]. -/
theorem complete_satisfiable (c : Config) :
    ∃ (σ : Type) (e : Engine σ), EngineObligations c e ∧
      (∀ role conn, ∃ read, e.Driver c role conn read) ∧
      (∀ x, e.Reachable c x → Inv c (e.view x) ∧
        (e.view x).tcp.length ≤ c.tcpLimit ∧
        (e.view x).connections.length ≤ c.transport.connectionLimit ∧
        ∀ row ∈ (e.view x).connections, row.isOpen = true) ∧
      (∀ role conn x y b b' more, e.Reachable c x →
        e.Read c role conn x b more y b' →
          e.Reachable c y ∧ Capacity.Steps c (e.view x) (e.view y)) ∧
      (∀ x conn remote lp rp role, e.Reachable c x →
        Enabled c (e.view x) (.opened conn remote lp rp role) →
          ConnectionRoom c (e.view x) ∧
          (e.view (e.step x (.opened conn remote lp rp role)).2).connections.length =
            (e.view x).connections.length + 1) ∧
      (∀ x conn, e.Reachable c x →
        e.view (e.step x (.close conn)).2 = Spec.close (e.view x) conn) := by
  refine ⟨_, engine c, satisfiable c, driver_exists c (engine c), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have steps : ∃ data, Capacity.Steps c (initial data) x.1 := by
      induction hx with
      | start data _ => exact ⟨data, .refl⟩
      | step x i _ hi ih =>
        obtain ⟨data, hs⟩ := ih
        exact ⟨data, hs.tail ⟨i, _, pick_spec hi⟩⟩
    obtain ⟨data, hs⟩ := steps
    exact ⟨(reach_good hx).1, Capacity.tcp_bounded hs, Capacity.connections_bounded hs,
      Capacity.live_bounded_history hs⟩
  · intro role conn x y b b' more hx hr
    exact ⟨hr.reachable (satisfiable c) hx, read_transitions (satisfiable c) hx hr⟩
  · intro x conn remote lp rp role hx hi
    exact Capacity.opened_reservation ((satisfiable c).step x _ hx hi)
  · intro x conn _
    have close_unique : ∀ o t, Transition c x.1 (.close conn) o t →
        t = Spec.close x.1 conn := by
      intro o t ht
      cases ht
      rfl
    have ht := pick_spec (c := c) (s := x.1) (i := .close conn)
      ⟨_, _, Transition.close x.1 conn⟩
    exact close_unique _ _ ht

#print axioms read_exists
#print axioms driver_exists
#print axioms driver_feeds
#print axioms driver_backpressure
#print axioms satisfiable
#print axioms obligations_satisfiable
#print axioms feed_transitions
#print axioms read_transitions
#print axioms complete_satisfiable


/-! ## The obligations are not vacuous

Concrete runs of `engine cfg` from its start, for an ordinary configuration
with retries. Each step is the one transition the spec allows for that input
at that state, so the engine's state is known exactly; the internal steps are
the ones the engine itself offers. -/

def cfgTransport : TransportRequirements :=
  { connectionLimit := 2
    connectionPositive := by decide
    listeningPorts := [502]
    servicePort := 502
    listens := by decide
    portRange := by decide
    portsInRange := by decide
    management := .automatic
    policy :=
      { securityMode := false
        permission := fun _ => none
        marked := fun _ => false
        priorityCapacity := 0
        ordinaryCapacity := 2
        priorityPeerLimit := fun _ => 0
        prioritySlots := []
        clientCapacity := 2 }
    policyOk := by simp [Modbus.ConnectionPolicy.WellFormed]
    defaultCorrect := rfl
    noDelay := true
    reuseAddress := true
    keepalive := true
    options := by decide
    receiveBuffer := 260
    sendBuffer := 260
    driverResources := 1024
    flowControl := by decide
    localAddress := 167772161
    subnetMask := 4294967040
    defaultGateway := 167772414
    ip := by unfold Modbus.IpConfigurationOk; decide }

/-- Two client and two server transactions, four output places, a one second
response timeout and one retry; every function code is offered. -/
def cfg : Config :=
  { clientLimit := 2
    serverLimit := 2
    limits := by decide
    tcpLimit := 4
    tcpPositive := by decide
    timeoutMs := 1000
    reasonableResponseMs := 100
    timeoutPositive := by decide
    retries := 1
    retryDelay := fun _ => by decide
    caps :=
      { supportsFunction := fun _ => true
        supportsCanopen := false
        supportsIdentification := false
        overlay := fun _ _ => False
        extension := fun _ _ _ _ => False
        programming := fun _ => false }
    transport := cfgTransport }

/-- A device with no mapped data. -/
def dev : DataModel :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none,
    fun _ _ => none, fun _ => none, fun _ => none, 1, false, []⟩

theorem dev_valid : dev.WellFormed cfg.caps.supportsIdentification := by
  simp [DataModel.WellFormed, dev, cfg]

/-- A step whose transition is the only one allowed. -/
theorem step_of {c : Config} {x : State × List Work} {i : Input} {o : Observation} {T : State}
    (ht : Transition c x.1 i o T) (u : ∀ o' t, Transition c x.1 i o' t → t = T) :
    ((engine c).step x i).2 = (T, refresh c x.2 T) := by
  have := u _ _ (pick_spec ⟨o, T, ht⟩)
  simp only [engine, this]

theorem head_of_only {l : List Work} {w0 : Work} (h : ∀ w, w ∈ l ↔ w = w0) :
    l.head? = some w0 := by
  cases l with
  | nil => exact absurd ((h w0).mpr rfl) (by simp)
  | cons a l => simp [(h a).mp List.mem_cons_self]

/-- When exactly one piece of work is due, the engine offers it. -/
theorem offers {c : Config} {ag : List Work} {T : State} {w0 : Work}
    (h : ∀ w, Cand c T w ↔ w = w0) :
    (engine c).internal (T, refresh c ag T) = some (inputOf T w0) := by
  show (refresh c ag T).head?.map (inputOf T) = _
  rw [head_of_only (fun w => refresh_mem.trans (h w))]
  rfl

theorem queue_det {c : Config} {s t : State} {i : Input} {o : Observation} {k : Nat}
    (h : Transition c s i o t) (hi : i = .queueResponse k) :
    ∃ slot r, slot ∈ s.slots ∧ slot.key = k ∧ slot.phase = .ready r ∧
      t = { s with tcp := s.tcp ++
        [responseOutput (some slot.key) slot.connection slot.tid slot.unit r] } := by
  cases h <;> cases hi
  exact ⟨_, _, ‹_›, rfl, ‹_›, rfl⟩

theorem sendOk_det {c : Config} {s t : State} {i : Input} {o : Observation} {k a : Nat}
    (h : Transition c s i o t) (hi : i = .sendResult k a true) :
    (∃ p ∈ s.pending, p.key = k ∧ p.phase = .sending ∧
      t = { s with pending := s.pending.map (fun x => if x.key = p.key then
        { x with phase := .awaiting (s.now + c.timeoutMs) } else x) }) ∨
    ((∀ p ∈ s.pending, p.key = k → p.attempt = a → p.phase ≠ .sending) ∧ t = s) := by
  cases h <;> cases hi
  · exact Or.inl ⟨_, ‹_›, rfl, ‹_›, rfl⟩
  · exact Or.inr ⟨‹_›, rfl⟩

theorem retry_det {c : Config} {s t : State} {i : Input} {o : Observation} {k : Nat}
    {tid : Fin 65536} (h : Transition c s i o t) (hi : i = .retry k tid) :
    ∃ p ∈ s.pending, p.key = k ∧ t = retryPending s p tid := by
  cases h <;> cases hi
  exact ⟨_, ‹_›, rfl, rfl⟩

theorem error_det {c : Config} {s t : State} {i : Input} {o : Observation} {k : Nat}
    {code : Byte} (h : Transition c s i o t) (hi : i = .processError k code) :
    (Stale s k ∧ t = s) ∨ ∃ slot q, Waiting s slot q ∧ slot.key = k ∧
      t = finish s slot s.data (.exception (q.functionCode + 128) code) := by
  cases h <;> cases hi
  · exact Or.inr ⟨_, _, ‹_›, rfl, rfl⟩
  · exact Or.inr ⟨_, _, ‹_›, rfl, rfl⟩
  · exact Or.inr ⟨_, _, ‹_›, rfl, rfl⟩
  · exact Or.inl ⟨‹_›, rfl⟩

theorem cont_det {c : Config} {s t : State} {i : Input} {o : Observation} {k : Nat}
    {tid : Fin 65536} (h : Transition c s i o t) (hi : i = .continueStream k tid) :
    ∃ st ∈ s.streams, st.key = k ∧
      t = submit c { s with streams := s.streams.map (fun x =>
          if x.key = st.key then { x with pending := true } else x) }
        st.demand st.connection tid st.unit st.target
        (.readDeviceIdentification st.code st.nextObject) (some st.key) := by
  cases h <;> cases hi
  exact ⟨_, ‹_›, rfl, rfl⟩

theorem drain_det {c : Config} {s t : State} {i : Input} {o : Observation}
    (h : Transition c s i o t) (hi : i = .drainTcp) :
    o = .tcp (drainTcp s).1 ∧ t = (drainTcp s).2 := by
  cases h <;> cases hi
  exact ⟨rfl, rfl⟩

/-- A drain hands the queue head to TCP management. -/
theorem drain_step {c : Config} (x : State × List Work) :
    ((engine c).step x .drainTcp).1 = .tcp (drainTcp x.1).1 ∧
      ((engine c).step x .drainTcp).2 = ((drainTcp x.1).2, refresh c x.2 (drainTcp x.1).2) := by
  have h := drain_det (pick_spec (c := c) (s := x.1) (i := .drainTcp) ⟨_, _, .drainTcp x.1⟩) rfl
  simp only [engine, h.1, h.2, and_self]

/-! ### A ready reply is handed to TCP (progress, second clause) -/

def srvOpened : State :=
  { initial dev with
    nextConnection := 0 + 1
    connections := (initial dev).connections ++ [⟨0, 0, 502, 1025, .server, true⟩] }

def srvAsk : Input := .indication 0 ⟨0, 0, 0xFF, .serialOnly 7⟩

def srvReady : State := refuse srvOpened 0 0 0xFF 7 1

def srvQueued : State :=
  { srvReady with tcp := srvReady.tcp ++
      [responseOutput (some 0) 0 0 0xFF (.exception (7 + 128) 1)] }

theorem srv_open : Transition cfg (initial dev) (.opened 0 0 502 1025 .server) .none srvOpened :=
  .opened _ 0 0 502 1025 .server (by simp [initial, Admission.Unused]) (by simp [cfg, cfgTransport])
    (by simp [ConnectionRoom, initial, cfg, cfgTransport])

theorem srv_open_only : ∀ o t, Transition cfg (initial dev) (.opened 0 0 502 1025 .server) o t →
    t = srvOpened := by
  intro o t h; cases h; rfl

theorem srv_live : Open srvOpened 0 .server := by simp [Open, srvOpened, initial]

/-- The provider fills both reserved rows, cannot report a third accepted
open, then reports a close and admits a replacement using the released
row. These are steps of the witness from its start [TCP 4.2.1.1]. -/
theorem run_provider_admission :
    let x1 := ((engine cfg).step ((engine cfg).start dev) (.opened 0 0 502 1025 .server)).2
    let x2 := ((engine cfg).step x1 (.opened 1 1 502 1025 .server)).2
    let x3 := ((engine cfg).step x2 (.close 0)).2
    let x4 := ((engine cfg).step x3 (.opened 2 2 502 1025 .server)).2
    ((engine cfg).view x2).connections.length = 2 ∧
      ¬Enabled cfg ((engine cfg).view x2) (.opened 2 2 502 1025 .server) ∧
      (((engine cfg).view x3).connections.map Connection.id) = [1] ∧
      (((engine cfg).view x4).connections.map Connection.id) = [1, 2] := by
  intro x1 x2 x3 x4
  let s2 : State :=
    { srvOpened with
      nextConnection := 2
      connections := srvOpened.connections ++ [⟨1, 1, 502, 1025, .server, true⟩] }
  let s3 := Spec.close s2 0
  let s4 : State :=
    { s3 with
      nextConnection := 3
      connections := s3.connections ++ [⟨2, 2, 502, 1025, .server, true⟩] }
  have e1 : x1 = (srvOpened, refresh cfg [] srvOpened) := step_of srv_open srv_open_only
  have t2 : Transition cfg srvOpened (.opened 1 1 502 1025 .server) .none s2 :=
    .opened _ _ _ _ _ _ (by simp [srvOpened, initial, Admission.Unused]) (by simp [cfg, cfgTransport])
      (by simp [ConnectionRoom, srvOpened, initial, cfg, cfgTransport])
  have e2 : x2 = (s2, refresh cfg x1.2 s2) := by
    show ((engine cfg).step x1 _).2 = _
    rw [e1]
    exact step_of t2 (by intro o t ht; cases ht; rfl)
  have e3 : x3 = (s3, refresh cfg x2.2 s3) := by
    show ((engine cfg).step x2 _).2 = _
    rw [e2]
    exact step_of (.close s2 0) (by intro o t ht; cases ht; rfl)
  have t4 : Transition cfg s3 (.opened 2 2 502 1025 .server) .none s4 :=
    .opened _ _ _ _ _ _ (by simp [s3, s2, Spec.close, Admission.Unused]) (by simp [cfg, cfgTransport])
      (by simp [ConnectionRoom, s3, s2, Spec.close, srvOpened, initial, cfg, cfgTransport])
  have e4 : x4 = (s4, refresh cfg x3.2 s4) := by
    show ((engine cfg).step x3 _).2 = _
    rw [e3]
    exact step_of t4 (by intro o t ht; cases ht; rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]; rfl
  · rw [e2]
    rintro ⟨o, t, ht⟩
    cases ht with
    | opened _ _ _ _ _ _ _ reserved =>
      simp [ConnectionRoom, s2, srvOpened, initial, cfg, cfgTransport, engine] at reserved
  · rw [e3]; rfl
  · rw [e4]; rfl

theorem srv_ask : Transition cfg srvOpened srvAsk .none srvReady :=
  .serialOnly _ 0 0 0xFF 7 srv_live (by simp) (by simp [srvOpened, initial, cfg])
    (by simp [TcpRoom, held, srvOpened, initial, cfg])

theorem srv_ask_only : ∀ o t, Transition cfg srvOpened srvAsk o t → t = srvReady := by
  intro o t h
  cases h with
  | wrongProtocol _ _ _ bad => exact absurd rfl bad
  | closedIndication _ _ closed => exact absurd srv_live closed
  | busySerial _ _ _ _ _ _ full => simp [srvOpened, initial, cfg] at full
  | serialOnly => rfl

theorem srv_due : ∀ w, Cand cfg srvReady w ↔ w = .reply 0 := by
  intro w
  cases w <;> simp [Cand, srvReady, refuse, srvOpened, initial, Bad]


def slot0 : Slot := ⟨0, 0, 0, 0xFF, .ready (.exception (7 + 128) 1)⟩

theorem srvReady_slots : srvReady.slots = [slot0] := rfl

theorem srv_queue : Transition cfg srvReady (.queueResponse 0) .none srvQueued :=
  Transition.queueResponse srvReady slot0 _ (by simp [srvReady_slots]) rfl
    (by simp [Open, srvReady, refuse, srvOpened, initial, slot0])
    (by simp [srvReady, refuse, srvOpened, initial])
    (by simp [srvReady, refuse, srvOpened, initial, cfg])

theorem srv_queue_only : ∀ o t, Transition cfg srvReady (.queueResponse 0) o t → t = srvQueued := by
  intro o t h
  obtain ⟨slot, r, hs, -, hr, rfl⟩ := queue_det h rfl
  rw [srvReady_slots, List.mem_singleton] at hs
  subst hs
  cases hr
  rfl

/-- Run: open a server connection, receive a serial-only request (its 01
reply is ready at once), and the engine offers to queue the reply; taking
that step and one drain hands the reply to TCP management and releases the
slot [TCP 4.4.2.5]. -/
theorem run_reply :
    let x1 := ((engine cfg).step ((engine cfg).start dev) (.opened 0 0 502 1025 .server)).2
    let x2 := ((engine cfg).step x1 srvAsk).2
    let x3 := ((engine cfg).step x2 (.queueResponse 0)).2
    let x4 := (engine cfg).step x3 .drainTcp
    slot0 ∈ ((engine cfg).view x2).slots ∧
      (engine cfg).internal x2 = some (.queueResponse 0) ∧
      x4.1 = .tcp (some (responseOutput (some 0) 0 0 0xFF (.exception (7 + 128) 1))) ∧
      ((engine cfg).view x4.2).slots = [] := by
  intro x1 x2 x3 x4
  have e1 : x1 = (srvOpened, refresh cfg [] srvOpened) := step_of srv_open srv_open_only
  have e2 : x2 = (srvReady, refresh cfg x1.2 srvReady) := by
    show ((engine cfg).step x1 srvAsk).2 = _
    rw [e1]; exact step_of srv_ask srv_ask_only
  have e3 : x3 = (srvQueued, refresh cfg x2.2 srvQueued) := by
    show ((engine cfg).step x2 _).2 = _
    rw [e2]; exact step_of srv_queue srv_queue_only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]; simp [engine, srvReady_slots]
  · rw [e2]; exact offers srv_due
  · show ((engine cfg).step x3 .drainTcp).1 = _
    rw [(drain_step x3).1, e3]; rfl
  · show (((engine cfg).step x3 .drainTcp).2).1.slots = []
    rw [(drain_step x3).2, e3]; rfl

/-! ### A driver delivers an arriving request (`Interface.Engine.Driver`) -/

/-- The bytes of the serial-only request `srvAsk` carries. -/
def srvAdu : Modbus.Adu := ⟨0, 0, 0xFF, [0x07]⟩

theorem srvAdu_valid : srvAdu.WellFormed := by decide

/-- On a fresh server connection, every driver that meets
`Interface.Engine.Driver` reads the arriving request whole, keeps nothing,
and feeds it to the engine, which then holds the request's slot with its
ready reply [TCP 3.1.2, 4.4.2.2]. -/
theorem run_driver (read : State × List Work → RecvBuffer → Bytes →
      (State × List Work) × RecvBuffer × Bytes)
    (hd : (engine cfg).Driver cfg .server 0 read) :
    let x1 := ((engine cfg).step ((engine cfg).start dev) (.opened 0 0 502 1025 .server)).2
    read x1 (.bytes []) (Modbus.encodeAdu srvAdu) =
        ((engine cfg).feed .server 0 x1 [srvAdu], .bytes [], []) ∧
      ((engine cfg).view ((engine cfg).feed .server 0 x1 [srvAdu])).slots = [slot0] := by
  intro x1
  have e1 : x1 = (srvOpened, refresh cfg [] srvOpened) := step_of srv_open srv_open_only
  have room : ReadRoom cfg .server ((engine cfg).view x1) := by
    rw [e1]; simp [ReadRoom, TcpRoom, held, engine, srvOpened, initial, cfg]
  refine ⟨driver_feeds hd srvAdu_valid room, ?_⟩
  have ask : (engine cfg).inbound .server 0 x1 srvAdu = srvAsk := rfl
  show (((engine cfg).step x1 ((engine cfg).inbound .server 0 x1 srvAdu)).2).1.slots = _
  rw [ask, e1, step_of srv_ask srv_ask_only]
  exact srvReady_slots

/-- A real wire request with an overflowing address span is admitted and
becomes the required exception reply, rather than escaping the transition
obligation [APP 4.4, 4.5, 7; TCP 4.4.2.2]. -/
theorem run_static_address :
    let x1 := ((engine cfg).step ((engine cfg).start dev) (.opened 0 0 502 1025 .server)).2
    let a : Modbus.Adu := ⟨0, 0, 0xFF, [1, 0xFF, 0xFF, 0, 2]⟩
    let x2 := (engine cfg).feed .server 0 x1 [a]
    ((engine cfg).view x2).slots = [⟨0, 0, 0, 0xFF, .ready (.exception 129 2)⟩] := by
  intro x1 a x2
  have e1 : x1 = (srvOpened, refresh cfg [] srvOpened) := step_of srv_open srv_open_only
  let rejected : Input := .indication 0
    ⟨0, 0, 0xFF, .rejected ⟨1, by decide⟩ .addressOutOfRange [.coils 65535 2]⟩
  have room : TcpRoom cfg srvOpened := by simp [TcpRoom, held, cfg, srvOpened, initial]
  have allowed : FunctionAllowed cfg srvOpened 1 .addressOutOfRange := by
    simp [FunctionAllowed, cfg, srvOpened, initial]
  have tr : Transition cfg srvOpened rejected .none (refuse srvOpened 0 0 0xFF 1 2) :=
    .rejected _ _ _ _ _ _ _ _ srv_live (by simp [cfg, srvOpened, initial]) allowed
      (by simp [SyntaxRefusal, ProbeOk, RangeExists]) room
  have unique : ∀ o t, Transition cfg srvOpened rejected o t →
      t = refuse srvOpened 0 0 0xFF 1 2 := by
    intro o t ht
    dsimp only [rejected] at ht
    cases ht with
    | wrongProtocol _ _ _ bad => exact absurd rfl bad
    | closedIndication _ _ closed => exact absurd srv_live closed
    | busyRejected =>
      have full := ‹cfg.serverLimit ≤ srvOpened.slots.length›
      simp [cfg, srvOpened, initial] at full
    | rejectedUnsupported _ _ _ _ _ _ _ _ bad => exact absurd allowed bad
    | rejected =>
      have refusal := ‹SyntaxRefusal srvOpened.data .addressOutOfRange [.coils 65535 2] _›
      rw [refusal.1]
  change (((engine cfg).step x1 rejected).2).1.slots = _
  rw [e1, step_of tr unique]
  rfl

/-! ### A failing request is answered (progress, fourth clause) -/

def q0 : Request := .readHoldingRegisters 4 1

theorem q0_valid : q0.Valid := by
  unfold q0 Request.Valid Request.FieldsValid Request.staticAddressOk; decide

def srvReq : Input := .indication 0 ⟨0, 0, 0xFF, .decoded q0⟩

def slotW : Slot := ⟨0, 0, 0, 0xFF, .executing q0⟩

def srvWait : State :=
  { srvOpened with
    nextKey := srvOpened.nextKey + 1
    slots := srvOpened.slots ++ [⟨srvOpened.nextKey, 0, 0, 0xFF, .executing q0⟩]
    backend := srvOpened.backend ++ [⟨srvOpened.nextKey, 0, q0⟩] }

theorem srvWait_slots : srvWait.slots = [slotW] := rfl

theorem srv_req : Transition cfg srvOpened srvReq .none srvWait :=
  Transition.accept srvOpened 0 0 0xFF q0 srv_live q0_valid (by simp [srvOpened, initial, cfg])
    (by simp [Supported, cfg, q0]) (by simp [srvOpened, initial])
    (by simp [TcpRoom, held, srvOpened, initial, cfg])

theorem srv_req_only : ∀ o t, Transition cfg srvOpened srvReq o t → t = srvWait := by
  intro o t h
  cases h with
  | wrongProtocol _ _ _ bad => exact absurd rfl bad
  | closedIndication _ _ closed => exact absurd srv_live closed
  | busyDecoded _ _ _ _ _ _ full => simp [srvOpened, initial, cfg] at full
  | unsupported _ _ _ _ _ _ _ bad =>
    rcases bad with bad | bad
    · exact absurd (by simp [Supported, cfg, q0]) bad
    · simp [srvOpened, initial] at bad
  | accept => rfl

/-- The address 4 is not mapped, so processing fails with 02 [APP 4.5, 7]. -/
theorem q0_address : ¬AddressOk srvWait.data q0 := by
  simp [AddressOk, RangeExists, srvWait, srvOpened, initial, dev, q0]

theorem srv_wait_due : ∀ w, Cand cfg srvWait w ↔ w = .error 0 := by
  intro w
  cases w with
  | reply k => simp [Cand, srvWait_slots, slotW]
  | error k =>
    simp only [Cand, srvWait_slots, List.mem_singleton, exists_eq_left, slotW]
    constructor
    · rintro ⟨rfl, -⟩; rfl
    · intro h
      cases h
      exact ⟨rfl, q0, rfl, fun g => q0_address g.2.1⟩
  | retry k => simp [Cand, srvWait, srvOpened, initial]
  | stream k => simp [Cand, srvWait, srvOpened, initial]

theorem errCode_wait : errCode srvWait q0 = 2 := by
  unfold errCode
  rw [ite_eq_right (by simp [srvWait, srvOpened, initial]), ite_eq_right q0_address]

def srvAnswered : State :=
  finish srvWait slotW srvWait.data (.exception (q0.functionCode + 128) 2)

theorem srv_waiting : Waiting srvWait slotW q0 :=
  ⟨by simp [srvWait_slots], rfl, by simp [Open, srvWait, srvOpened, initial, slotW]⟩

theorem srv_answer : Transition cfg srvWait (.processError 0 2) .none srvAnswered :=
  Transition.addressError srvWait slotW q0 srv_waiting q0_address (by simp [srvWait, srvOpened, initial])

theorem srv_answer_only : ∀ o t, Transition cfg srvWait (.processError 0 2) o t →
    t = srvAnswered := by
  intro o t h
  rcases error_det h rfl with ⟨stale, -⟩ | ⟨slot, q, waiting, -, rfl⟩
  · exact absurd rfl (stale slotW (by simp [srvWait_slots]) rfl q0)
  · have hs := waiting.1
    rw [srvWait_slots, List.mem_singleton] at hs
    subst hs
    have := waiting.2.1
    cases this
    rfl

/-- Run: open a server connection and receive a read of an unmapped
register. The request waits with a failing address check; the engine offers
to answer it, and taking that step makes its 02 reply ready
[APP 4.5, 7; TCP 4.4.2.2]. -/
theorem run_error :
    let x1 := ((engine cfg).step ((engine cfg).start dev) (.opened 0 0 502 1025 .server)).2
    let x2 := ((engine cfg).step x1 srvReq).2
    let x3 := ((engine cfg).step x2 (.processError 0 2)).2
    Waiting ((engine cfg).view x2) slotW q0 ∧ ¬AddressOk ((engine cfg).view x2).data q0 ∧
      (engine cfg).internal x2 = some (.processError 0 2) ∧
      ((engine cfg).view x3).slots = [⟨0, 0, 0, 0xFF, .ready (.exception 131 2)⟩] := by
  intro x1 x2 x3
  have e1 : x1 = (srvOpened, refresh cfg [] srvOpened) := step_of srv_open srv_open_only
  have e2 : x2 = (srvWait, refresh cfg x1.2 srvWait) := by
    show ((engine cfg).step x1 srvReq).2 = _
    rw [e1]; exact step_of srv_req srv_req_only
  have e3 : x3 = (srvAnswered, refresh cfg x2.2 srvAnswered) := by
    show ((engine cfg).step x2 _).2 = _
    rw [e2]; exact step_of srv_answer srv_answer_only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]; exact srv_waiting
  · rw [e2]; exact q0_address
  · rw [e2, offers srv_wait_due]
    show some (Input.processError 0 (errCode srvWait q0)) = _
    rw [errCode_wait]
  · rw [e3]; rfl


/-! ### A queued request is sent, and a timed-out one retried (progress, first clause) -/

def cliOpened : State :=
  { initial dev with
    nextConnection := 1 + 1
    connections := (initial dev).connections ++ [⟨1, 1, 1025, 502, .client, true⟩] }

theorem cli_live : Open cliOpened 1 .client := by simp [Open, cliOpened, initial]

theorem cli_open : Transition cfg (initial dev) (.opened 1 1 1025 502 .client) .none cliOpened :=
  .opened _ 1 1 1025 502 .client (by simp [initial, Admission.Unused])
    ⟨by decide, by simp [cfg, cfgTransport], by simp [initial]⟩
    (by simp [ConnectionRoom, initial, cfg, cfgTransport])

theorem cli_open_only : ∀ o t, Transition cfg (initial dev) (.opened 1 1 1025 502 .client) o t →
    t = cliOpened := by
  intro o t h; cases h; rfl

def cliAsk : Input := .submit 7 1 0 0xFF .direct q0

def cliQueued : State := submit cfg cliOpened 7 1 0 0xFF .direct q0 none

theorem cli_submit : Transition cfg cliOpened cliAsk .none cliQueued :=
  Transition.submit cliOpened 7 1 0 0xFF .direct q0 cli_live q0_valid (by left; rfl) rfl
    (by decide) ⟨by simp [cliOpened, initial, cfg], by simp [TcpRoom, held, cliOpened, initial, cfg]⟩
    (by simp [FreeTid, cliOpened, initial])

theorem cli_submit_only : ∀ o t, Transition cfg cliOpened cliAsk o t → t = cliQueued := by
  intro o t h
  cases h with
  | submit => rfl
  | invalid _ _ _ _ _ _ _ bad =>
    exfalso
    rcases bad with bad | bad | bad | bad
    · exact bad q0_valid
    · exact bad (by left; rfl)
    · exact absurd bad (by decide)
    · exact absurd bad (by decide)
  | full _ _ _ _ _ _ _ full =>
    exfalso
    rcases full with full | full
    · simp [cliOpened, initial, cfg] at full
    · exact full (by simp [TcpRoom, held, cliOpened, initial, cfg])
  | submitClosed _ _ _ _ _ _ closed => exact absurd cli_live closed

def cliSending : State := (drainTcp cliQueued).2

def pSend : Pending := ⟨0, 7, 1, 0, 0xFF, .direct, q0, .sending, 0, 1, true, none⟩

theorem cliSending_pending : cliSending.pending = [pSend] := rfl

def cliAwait : State :=
  { cliSending with pending := cliSending.pending.map (fun x => if x.key = pSend.key then
      { x with phase := .awaiting (cliSending.now + cfg.timeoutMs) } else x) }

theorem cli_sendOk : Transition cfg cliSending (.sendResult 0 0 true) .none cliAwait :=
  Transition.sendOk cliSending pSend (by simp [cliSending_pending]) rfl

theorem cli_sendOk_only : ∀ o t, Transition cfg cliSending (.sendResult 0 0 true) o t →
    t = cliAwait := by
  intro o t h
  rcases sendOk_det h rfl with ⟨p, hp, -, -, rfl⟩ | ⟨stale, -⟩
  · rw [cliSending_pending, List.mem_singleton] at hp
    subst hp; rfl
  · exact absurd rfl (stale pSend (by simp [cliSending_pending]) rfl rfl)

def cliExpired : State := tick cliAwait 1000

def pReady : Pending := ⟨0, 7, 1, 0, 0xFF, .direct, q0, .retryReady, 0, 0, true, none⟩

theorem cliExpired_pending : cliExpired.pending = [pReady] := rfl

theorem cli_tick : Transition cfg cliAwait (.tick 1000) .none cliExpired := .tick _ _

theorem cli_tick_only : ∀ o t, Transition cfg cliAwait (.tick 1000) o t → t = cliExpired := by
  intro o t h; cases h; rfl

theorem cliExpired_slots : cliExpired.slots = [] := rfl
theorem cliExpired_streams : cliExpired.streams = [] := rfl
theorem cliExpired_tcp : cliExpired.tcp = [] := rfl
theorem cliExpired_connections :
    cliExpired.connections = [⟨1, 1, 1025, 502, .client, true⟩] := rfl

theorem cli_expired_due : ∀ w, Cand cfg cliExpired w ↔ w = .retry 0 := by
  intro w
  cases w with
  | reply k => simp [Cand, cliExpired_slots]
  | error k => simp [Cand, cliExpired_slots]
  | retry k =>
    simp only [Cand, cliExpired_pending, List.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨rfl, -⟩; rfl
    · intro h; cases h; exact ⟨rfl, rfl⟩
  | stream k => simp [Cand, cliExpired_streams]

def cliRetried : State := retryPending cliExpired pReady 0

theorem cli_retry : Transition cfg cliExpired (.retry 0 0) .none cliRetried :=
  Transition.retry cliExpired pReady 0 (by simp [cliExpired_pending]) rfl
    (by simp [Open, cliExpired_connections, pReady])
    (by simp [FreeTid, cliExpired_pending])
    (by simp [cliExpired_tcp, cfg])

theorem cli_retry_only : ∀ o t, Transition cfg cliExpired (.retry 0 0) o t → t = cliRetried := by
  intro o t h
  obtain ⟨p, hp, -, rfl⟩ := retry_det h rfl
  rw [cliExpired_pending, List.mem_singleton] at hp
  subst hp; rfl

/-- Run: open a client connection and submit a read. The queued request is
handed to TCP at the first drain [TCP 4.4.1.1]. After Send OK and a full
timeout with one retry left, the transaction is ready to retry; the engine
offers the retry, and taking it queues the request again with a new attempt
number, which the next drain sends [TCP 4.4.1.1, 4.4.1.4]. -/
theorem run_send_retry :
    let x1 := ((engine cfg).step ((engine cfg).start dev) (.opened 1 1 1025 502 .client)).2
    let x2 := ((engine cfg).step x1 cliAsk).2
    let y3 := (engine cfg).step x2 .drainTcp
    let x4 := ((engine cfg).step y3.2 (.sendResult 0 0 true)).2
    let x5 := ((engine cfg).step x4 (.tick 1000)).2
    let x6 := ((engine cfg).step x5 (.retry 0 0)).2
    let y7 := (engine cfg).step x6 .drainTcp
    ((engine cfg).view x2).pending.map Pending.phase = [.queued] ∧
      y3.1 = .tcp (some (.request 0 0 1 1 ⟨0, 0, 0xFF, q0⟩)) ∧
      ((engine cfg).view y3.2).pending.map Pending.phase = [.sending] ∧
      ((engine cfg).view x5).pending.map Pending.phase = [.retryReady] ∧
      (engine cfg).internal x5 = some (.retry 0 0) ∧
      ((engine cfg).view x6).pending.map Pending.phase = [.queued] ∧
      y7.1 = .tcp (some (.request 0 1 1 1 ⟨0, 0, 0xFF, q0⟩)) := by
  intro x1 x2 y3 x4 x5 x6 y7
  have e1 : x1 = (cliOpened, refresh cfg [] cliOpened) := step_of cli_open cli_open_only
  have e2 : x2 = (cliQueued, refresh cfg x1.2 cliQueued) := by
    show ((engine cfg).step x1 cliAsk).2 = _
    rw [e1]; exact step_of cli_submit cli_submit_only
  have e3 : y3.2 = (cliSending, refresh cfg x2.2 cliSending) := by
    show ((engine cfg).step x2 .drainTcp).2 = _
    rw [(drain_step x2).2, e2]; rfl
  have e4 : x4 = (cliAwait, refresh cfg y3.2.2 cliAwait) := by
    show ((engine cfg).step y3.2 _).2 = _
    rw [e3]; exact step_of cli_sendOk cli_sendOk_only
  have e5 : x5 = (cliExpired, refresh cfg x4.2 cliExpired) := by
    show ((engine cfg).step x4 _).2 = _
    rw [e4]; exact step_of cli_tick cli_tick_only
  have e6 : x6 = (cliRetried, refresh cfg x5.2 cliRetried) := by
    show ((engine cfg).step x5 _).2 = _
    rw [e5]; exact step_of cli_retry cli_retry_only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e2]; rfl
  · show ((engine cfg).step x2 .drainTcp).1 = _
    rw [(drain_step x2).1, e2]; rfl
  · rw [e3]; rfl
  · rw [e5]; show cliExpired.pending.map Pending.phase = _; rw [cliExpired_pending]; rfl
  · rw [e5, offers cli_expired_due]
    simp [inputOf, cliExpired_pending, pReady]
  · rw [e6]; rfl
  · show ((engine cfg).step x6 .drainTcp).1 = _
    rw [(drain_step x6).1, e6]; rfl


/-! ### An identification stream is continued (progress, third clause) -/

def stAsk : Input := .startStream 7 1 0 0xFF .direct .basic

def stQueued : State :=
  submit cfg { cliOpened with streams := cliOpened.streams ++
      [⟨cliOpened.nextKey, 7, 1, 0xFF, .direct, .basic, 0, [], true⟩] }
    7 1 0 0xFF .direct (.readDeviceIdentification .basic 0) (some cliOpened.nextKey)

theorem st_start : Transition cfg cliOpened stAsk .none stQueued :=
  Transition.startStream cliOpened 7 1 0 0xFF .direct .basic cli_live (by decide) (by left; rfl)
    ⟨by simp [cliOpened, initial, cfg], by simp [TcpRoom, held, cliOpened, initial, cfg]⟩
    (by simp [FreeTid, cliOpened, initial])

theorem st_start_only : ∀ o t, Transition cfg cliOpened stAsk o t → t = stQueued := by
  intro o t h
  cases h with
  | startStream => rfl
  | streamFull _ _ _ _ _ _ _ full =>
    exfalso
    rcases full with full | full
    · simp [cliOpened, initial, cfg] at full
    · exact full (by simp [TcpRoom, held, cliOpened, initial, cfg])
  | streamClosed _ _ _ _ _ _ closed => exact absurd cli_live closed
  | streamInvalid _ _ _ _ _ _ _ bad =>
    exfalso
    rcases bad with bad | bad
    · cases bad
    · exact bad (by left; rfl)

def stSending : State := (drainTcp stQueued).2

def pStream : Pending :=
  ⟨0, 7, 1, 0, 0xFF, .direct, .readDeviceIdentification .basic 0, .sending, 0, 1, true, some 0⟩

theorem stSending_pending : stSending.pending = [pStream] := rfl

def stAwait : State :=
  { stSending with pending := stSending.pending.map (fun x => if x.key = pStream.key then
      { x with phase := .awaiting (stSending.now + cfg.timeoutMs) } else x) }

theorem st_sendOk : Transition cfg stSending (.sendResult 0 0 true) .none stAwait :=
  Transition.sendOk stSending pStream (by simp [stSending_pending]) rfl

theorem st_sendOk_only : ∀ o t, Transition cfg stSending (.sendResult 0 0 true) o t →
    t = stAwait := by
  intro o t h
  rcases sendOk_det h rfl with ⟨p, hp, -, -, rfl⟩ | ⟨stale, -⟩
  · rw [stSending_pending, List.mem_singleton] at hp
    subst hp; rfl
  · exact absurd rfl (stale pStream (by simp [stSending_pending]) rfl rfl)

def pStreamAwait : Pending :=
  ⟨0, 7, 1, 0, 0xFF, .direct, .readDeviceIdentification .basic 0, .awaiting 1000, 0, 1, true,
    some 0⟩

theorem stAwait_pending : stAwait.pending = [pStreamAwait] := rfl

theorem stAwait_connections :
    stAwait.connections = [⟨1, 1, 1025, 502, .client, true⟩] := rfl

/-- The first page: object 0, more to follow from object 1 [APP 6.21]. -/
def page : DevIdResponse := ⟨.basic, 1, true, 1, [(0, [])]⟩

def stReply : Input :=
  .response 1 ⟨0, 0, 0xFF, .ok (.normal (.readDeviceIdentification page))⟩

def stIdle : State :=
  acceptResponse stAwait pStreamAwait 0xFF (.normal (.readDeviceIdentification page))

theorem st_live : Open stAwait 1 .client := by simp [Open, stAwait_connections]

theorem st_good : Confirms stAwait pStreamAwait 0xFF
    (.normal (.readDeviceIdentification page)) := by
  refine ⟨by simp [GoodResponse, ResponseMatches, pStreamAwait, page], trivial, ?_⟩
  intro key hk st hst
  cases hk
  cases hst
  simp [PageOk, StreamSession.after, page]

theorem st_reply : Transition cfg stAwait stReply .none stIdle :=
  Transition.response stAwait 1 0 0xFF pStreamAwait _ st_live (by simp [stAwait_pending])
    ⟨rfl, rfl, rfl⟩ st_good

theorem st_reply_only : ∀ o t, Transition cfg stAwait stReply o t → t = stIdle := by
  intro o t h
  cases h with
  | unmatched _ _ _ missing =>
    exact absurd ⟨rfl, rfl, rfl⟩ (missing pStreamAwait (by simp [stAwait_pending]))
  | closedResponse _ _ closed => exact absurd st_live closed
  | responseProtocol _ _ _ _ _ _ bad => exact absurd rfl bad
  | response _ _ _ p _ _ hp =>
    rw [stAwait_pending, List.mem_singleton] at hp
    subst hp; rfl
  | badResponse _ _ _ p _ _ hp _ bad =>
    rw [stAwait_pending, List.mem_singleton] at hp
    subst hp; exact absurd st_good bad

def stSession : StreamSession := ⟨0, 7, 1, 0xFF, .direct, .basic, 1, [(0, [])], false⟩

theorem stIdle_streams : stIdle.streams = [stSession] := rfl
theorem stIdle_pending : stIdle.pending = [] := rfl
theorem stIdle_slots : stIdle.slots = [] := rfl
theorem stIdle_connections :
    stIdle.connections = [⟨1, 1, 1025, 502, .client, true⟩] := rfl
theorem stIdle_tcp : stIdle.tcp = [] := rfl

theorem st_idle_due : ∀ w, Cand cfg stIdle w ↔ w = .stream 0 := by
  intro w
  cases w with
  | reply k => simp [Cand, stIdle_slots]
  | error k => simp [Cand, stIdle_slots]
  | retry k => simp [Cand, stIdle_pending]
  | stream k =>
    simp only [Cand, stIdle_streams, stIdle_pending, List.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨rfl, -⟩; rfl
    · intro h; cases h; exact ⟨rfl, rfl, by simp [cfg]⟩

def stCont : State :=
  submit cfg { stIdle with streams := stIdle.streams.map (fun x =>
      if x.key = stSession.key then { x with pending := true } else x) }
    stSession.demand stSession.connection 0 stSession.unit stSession.target
    (.readDeviceIdentification stSession.code stSession.nextObject) (some stSession.key)

theorem st_cont : Transition cfg stIdle (.continueStream 0 0) .none stCont :=
  Transition.continueStream stIdle stSession 0 (by simp [stIdle_streams]) rfl
    (by simp [Open, stIdle_connections, stSession])
    ⟨by simp [stIdle_pending, cfg], by simp [stIdle_tcp, cfg]⟩
    (by simp [FreeTid, stIdle_pending])

theorem st_cont_only : ∀ o t, Transition cfg stIdle (.continueStream 0 0) o t → t = stCont := by
  intro o t h
  obtain ⟨st, hst, -, rfl⟩ := cont_det h rfl
  rw [stIdle_streams, List.mem_singleton] at hst
  subst hst; rfl

/-- Run: open a client connection and start a basic identification stream.
Its first request is sent and answered with a page that has more to follow
from object 1. The stream is then idle; the engine offers the continuation,
and taking it queues the request for object 1, which the next drain sends
[APP 6.21]. -/
theorem run_stream :
    let x1 := ((engine cfg).step ((engine cfg).start dev) (.opened 1 1 1025 502 .client)).2
    let x2 := ((engine cfg).step x1 stAsk).2
    let y3 := (engine cfg).step x2 .drainTcp
    let x4 := ((engine cfg).step y3.2 (.sendResult 0 0 true)).2
    let x5 := ((engine cfg).step x4 stReply).2
    let x6 := ((engine cfg).step x5 (.continueStream 0 0)).2
    let y7 := (engine cfg).step x6 .drainTcp
    y3.1 = .tcp (some (.request 0 0 1 1 ⟨0, 0, 0xFF, .readDeviceIdentification .basic 0⟩)) ∧
      ((engine cfg).view x5).streams = [stSession] ∧
      (engine cfg).internal x5 = some (.continueStream 0 0) ∧
      ((engine cfg).view x6).streams.map StreamSession.pending = [true] ∧
      y7.1 = .tcp (some (.request 1 0 1 1 ⟨0, 0, 0xFF, .readDeviceIdentification .basic 1⟩)) := by
  intro x1 x2 y3 x4 x5 x6 y7
  have e1 : x1 = (cliOpened, refresh cfg [] cliOpened) := step_of cli_open cli_open_only
  have e2 : x2 = (stQueued, refresh cfg x1.2 stQueued) := by
    show ((engine cfg).step x1 stAsk).2 = _
    rw [e1]; exact step_of st_start st_start_only
  have e3 : y3.2 = (stSending, refresh cfg x2.2 stSending) := by
    show ((engine cfg).step x2 .drainTcp).2 = _
    rw [(drain_step x2).2, e2]; rfl
  have e4 : x4 = (stAwait, refresh cfg y3.2.2 stAwait) := by
    show ((engine cfg).step y3.2 _).2 = _
    rw [e3]; exact step_of st_sendOk st_sendOk_only
  have e5 : x5 = (stIdle, refresh cfg x4.2 stIdle) := by
    show ((engine cfg).step x4 _).2 = _
    rw [e4]; exact step_of st_reply st_reply_only
  have e6 : x6 = (stCont, refresh cfg x5.2 stCont) := by
    show ((engine cfg).step x5 _).2 = _
    rw [e5]; exact step_of st_cont st_cont_only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ((engine cfg).step x2 .drainTcp).1 = _
    rw [(drain_step x2).1, e2]; rfl
  · rw [e5]; exact stIdle_streams
  · rw [e5, offers st_idle_due]
    simp [inputOf, stIdle_streams, stSession, freeTid, stIdle_pending]; rfl
  · rw [e6]; rfl
  · show ((engine cfg).step x6 .drainTcp).1 = _
    rw [(drain_step x6).1, e6]; rfl

/-! ### The progress hypotheses can be met

A driver that, on even steps, takes the engine's offered step (or drains
TCP when none is offered) and, on odd steps, drains the three queues in turn
gives a run that satisfies `Engine.Trace`, `ConsumersFair` and
`Engine.InternalFair`, for every configuration and every well-formed initial
data. So the progress obligation constrains real runs. -/

def driverInput (c : Config) (x : State × List Work) (n : Nat) : Input :=
  if n % 2 = 0 then ((engine c).internal x).getD .drainTcp
  else if (n / 2) % 3 = 0 then .drainTcp
  else if (n / 2) % 3 = 1 then .drainBackend
  else .drainConfirmation

def driverStates (c : Config) (data : DataModel) : Nat → State × List Work
  | 0 => (engine c).start data
  | n + 1 => ((engine c).step (driverStates c data n) (driverInput c (driverStates c data n) n)).2

def driverInputs (c : Config) (data : DataModel) (n : Nat) : Input :=
  driverInput c (driverStates c data n) n

theorem driver_enabled (c : Config) (x : State × List Work) (hx : (engine c).Reachable c x)
    (n : Nat) : Enabled c x.1 (driverInput c x n) := by
  unfold driverInput
  split
  · cases hi : (engine c).internal x with
    | none => exact ⟨_, _, .drainTcp x.1⟩
    | some i => exact ((satisfiable c).internal x i hx hi).2
  · split
    · exact ⟨_, _, .drainTcp x.1⟩
    · split
      · exact ⟨_, _, .drainBackend x.1⟩
      · exact ⟨_, _, .drainConfirmation x.1⟩

theorem fair_driver (c : Config) (data : DataModel)
    (valid : data.WellFormed c.caps.supportsIdentification) :
    (engine c).Trace c data (driverStates c data) (driverInputs c data) ∧
      ConsumersFair (fun n => (driverStates c data n).1) (driverInputs c data) ∧
      (engine c).InternalFair (driverStates c data) (driverInputs c data) := by
  have reach : ∀ n, (engine c).Reachable c (driverStates c data n) := by
    intro n
    induction n with
    | zero => exact .start data valid
    | succ n ih => exact .step _ _ ih (driver_enabled c _ ih n)
  have at6 : ∀ n r, r < 3 → driverInputs c data (6 * n + 2 * r + 1) =
      if r = 0 then .drainTcp else if r = 1 then .drainBackend else .drainConfirmation := by
    intro n r hr
    have h1 : (6 * n + 2 * r + 1) % 2 = 1 := by omega
    have h2 : ((6 * n + 2 * r + 1) / 2) % 3 = r := by omega
    simp only [driverInputs, driverInput, h1, h2]
    simp
  refine ⟨⟨valid, rfl, fun n => driver_enabled c _ (reach n) n, fun n => rfl⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n; exact ⟨6 * n + 1, by omega, Or.inr (by simpa using at6 n 0 (by omega))⟩
  · intro n; exact ⟨6 * n + 2 * 1 + 1, by omega, Or.inr (by simpa using at6 n 1 (by omega))⟩
  · intro n; exact ⟨6 * n + 2 * 2 + 1, by omega, Or.inr (by simpa using at6 n 2 (by omega))⟩
  · intro n
    refine ⟨2 * n, by omega, ?_⟩
    have even : 2 * n % 2 = 0 := by omega
    cases hi : (engine c).internal (driverStates c data (2 * n)) with
    | none => exact Or.inl rfl
    | some i => exact Or.inr (by simp [driverInputs, driverInput, even, hi])

/-- So every such run makes progress. -/
theorem driver_progress (c : Config) (data : DataModel)
    (valid : data.WellFormed c.caps.supportsIdentification) :
    Progress c (fun n => (driverStates c data n).1) :=
  let h := fair_driver c data valid
  (satisfiable c).progress data _ _ h.1 h.2.1 h.2.2

#print axioms fair_driver
#print axioms driver_progress
#print axioms run_reply
#print axioms run_provider_admission
#print axioms run_static_address
#print axioms run_driver
#print axioms run_error
#print axioms run_send_retry
#print axioms run_stream

end

end Spec.Satisfiable
