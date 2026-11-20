import ModbusEngineSpec

/-! # Reachable states

Facts every state reached by `Transition` from `initial` satisfies. They are
spec-only: no translation is imported. The capacity checks and the
satisfiability example use them.

The facts that matter for capacity are `held s ≤ c.tcpLimit` and the
correspondence between queued ADUs and the transactions that hold their
places: a queued request belongs to a queued client transaction, a queued
slot reply to a live server transaction, each at most once. Together they
give `tcp_le_held`: the queue never holds more than the places held
[TCP 4.1, 4.3.2, 4.4.1.1, 4.4.2.5]. -/

namespace Spec.Reach

open Spec

variable {c : Config} {s t : State}

/-- The client transaction a queued request belongs to. -/
def reqKey : TcpOutput → Option Nat
  | .request k _ _ _ _ => some k
  | _ => none

/-- The server transaction a queued reply belongs to. -/
def rspKey : TcpOutput → Option Nat
  | .response (some k) _ _ => some k
  | _ => none

/-- The invariant of reachable states. -/
structure Inv (c : Config) (s : State) : Prop where
  pendingKeys : (s.pending.map Pending.key).Nodup
  slotKeys : (s.slots.map Slot.key).Nodup
  streamKeys : (s.streams.map StreamSession.key).Nodup
  pendingFresh : ∀ p ∈ s.pending, p.key < s.nextKey
  slotFresh : ∀ x ∈ s.slots, x.key < s.nextKey
  streamFresh : ∀ x ∈ s.streams, x.key < s.nextKey
  slotOpen : ∀ x ∈ s.slots, Open s x.connection .server
  pendingOpen : ∀ p ∈ s.pending, Open s p.connection .client
  streamOpen : ∀ x ∈ s.streams, Open s x.connection .client
  tids : ∀ p ∈ s.pending, FreeTid s p.connection p.tid (some p.key)
  clients : s.pending.length ≤ c.clientLimit
  places : held s ≤ c.tcpLimit
  reqHolder : ∀ k a conn r adu, TcpOutput.request k a conn r adu ∈ s.tcp →
    ∃ p ∈ s.pending, p.key = k ∧ p.attempt = a ∧ p.connection = conn ∧ p.phase = .queued
  reqQueued : ∀ p ∈ s.pending, p.phase = .queued →
    ∃ r adu, TcpOutput.request p.key p.attempt p.connection r adu ∈ s.tcp
  reqKeys : (s.tcp.filterMap reqKey).Nodup
  rspHolder : ∀ k conn adu, TcpOutput.response (some k) conn adu ∈ s.tcp →
    ∃ x ∈ s.slots, x.key = k ∧ x.connection = conn
  rspKeys : (s.tcp.filterMap rspKey).Nodup
  /-- A stream with a page outstanding is not idle; only one page is
  outstanding per stream operation [APP 6.21]. -/
  streamLink : ∀ p ∈ s.pending, ∀ k, p.stream = some k →
    ∀ st ∈ s.streams, st.key = k → st.pending = true
  streamNodup : (s.pending.filterMap Pending.stream).Nodup
  streamRef : ∀ p ∈ s.pending, ∀ k, p.stream = some k → k < s.nextKey

/-! ## Counting -/

theorem length_le_of_subset : ∀ (l k : List Nat), l.Nodup → (∀ x ∈ l, x ∈ k) →
    l.length ≤ k.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, k, hn, hs => by
    have ha : a ∈ k := hs a List.mem_cons_self
    have hn' := List.nodup_cons.mp hn
    have ih := length_le_of_subset l (k.erase a) hn'.2 (fun x hx =>
      (List.mem_erase_of_ne (fun e => hn'.1 (by rw [← e]; exact hx))).mpr (hs x (List.mem_cons_of_mem _ hx)))
    have hl := List.length_erase_of_mem ha
    have hpos : 0 < k.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem length_lt_of_subset (l k : List Nat) (hn : l.Nodup) (hs : ∀ x ∈ l, x ∈ k)
    (y : Nat) (hy : y ∈ k) (hny : y ∉ l) : l.length < k.length := by
  have h := length_le_of_subset l (k.erase y) hn (fun x hx =>
    (List.mem_erase_of_ne (fun e => hny (by rw [← e]; exact hx))).mpr (hs x hx))
  have hl := List.length_erase_of_mem hy
  have hpos : 0 < k.length := List.length_pos_of_mem hy
  omega

theorem length_split : ∀ (l : List TcpOutput),
    l.length = (l.filter TcpOutput.unheld).length + (l.filterMap reqKey).length +
      (l.filterMap rspKey).length
  | [] => rfl
  | o :: l => by
    have ih := length_split l
    cases o with
    | request => simp [TcpOutput.unheld, reqKey, rspKey, List.filterMap_cons]; omega
    | response slot conn adu =>
      cases slot <;> simp [TcpOutput.unheld, reqKey, rspKey, List.filterMap_cons, List.filter_cons] <;> omega

theorem mem_reqKey {l : List TcpOutput} {k : Nat} :
    k ∈ l.filterMap reqKey ↔ ∃ a conn r adu, TcpOutput.request k a conn r adu ∈ l := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, he⟩
    cases o with
    | request k' a conn r adu => simp [reqKey] at he; subst he; exact ⟨a, conn, r, adu, ho⟩
    | response => simp [reqKey] at he
  · rintro ⟨a, conn, r, adu, h⟩
    exact ⟨_, h, rfl⟩

theorem mem_rspKey {l : List TcpOutput} {k : Nat} :
    k ∈ l.filterMap rspKey ↔ ∃ conn adu, TcpOutput.response (some k) conn adu ∈ l := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, he⟩
    cases o with
    | request => simp [rspKey] at he
    | response slot conn adu =>
      cases slot with
      | none => simp [rspKey] at he
      | some k' => simp [rspKey] at he; subst he; exact ⟨conn, adu, ho⟩
  · rintro ⟨conn, adu, h⟩
    exact ⟨_, h, rfl⟩

/-- Queued requests fit in the places client transactions hold; one that is
not queued leaves its place free. -/
theorem req_le (h : Inv c s) : (s.tcp.filterMap reqKey).length ≤ s.pending.length := by
  have := length_le_of_subset _ (s.pending.map Pending.key) h.reqKeys (fun k hk => by
    obtain ⟨a, conn, r, adu, hm⟩ := mem_reqKey.mp hk
    obtain ⟨p, hp, rfl, -⟩ := h.reqHolder _ _ _ _ _ hm
    exact List.mem_map_of_mem hp)
  simpa using this

/-- Two pending transactions with one key are the same. -/
theorem pending_unique (h : Inv c s) {p q : Pending} (hp : p ∈ s.pending) (hq : q ∈ s.pending)
    (e : p.key = q.key) : p = q :=
  List.inj_on_of_nodup_map h.pendingKeys hp hq e

theorem slot_unique (h : Inv c s) {x y : Slot} (hx : x ∈ s.slots) (hy : y ∈ s.slots)
    (e : x.key = y.key) : x = y :=
  List.inj_on_of_nodup_map h.slotKeys hx hy e

theorem stream_unique (h : Inv c s) {x y : StreamSession} (hx : x ∈ s.streams)
    (hy : y ∈ s.streams) (e : x.key = y.key) : x = y :=
  List.inj_on_of_nodup_map h.streamKeys hx hy e

theorem req_lt (h : Inv c s) {p : Pending} (hp : p ∈ s.pending) (hq : p.phase ≠ .queued) :
    (s.tcp.filterMap reqKey).length < s.pending.length := by
  have := length_lt_of_subset _ (s.pending.map Pending.key) h.reqKeys (fun k hk => by
      obtain ⟨a, conn, r, adu, hm⟩ := mem_reqKey.mp hk
      obtain ⟨p, hp, rfl, -⟩ := h.reqHolder _ _ _ _ _ hm
      exact List.mem_map_of_mem hp) p.key (List.mem_map_of_mem hp) (fun hk => by
      obtain ⟨a, conn, r, adu, hm⟩ := mem_reqKey.mp hk
      obtain ⟨p', hp', e, -, -, hph⟩ := h.reqHolder _ _ _ _ _ hm
      exact hq (pending_unique h hp' hp e ▸ hph))
  simpa using this

theorem rsp_le (h : Inv c s) : (s.tcp.filterMap rspKey).length ≤ s.slots.length := by
  have := length_le_of_subset _ (s.slots.map Slot.key) h.rspKeys (fun k hk => by
    obtain ⟨conn, adu, hm⟩ := mem_rspKey.mp hk
    obtain ⟨x, hx, rfl, -⟩ := h.rspHolder _ _ _ hm
    exact List.mem_map_of_mem hx)
  simpa using this

theorem rsp_lt (h : Inv c s) {x : Slot} (hx : x ∈ s.slots)
    (hq : ¬∃ conn a, TcpOutput.response (some x.key) conn a ∈ s.tcp) :
    (s.tcp.filterMap rspKey).length < s.slots.length := by
  have := length_lt_of_subset _ (s.slots.map Slot.key) h.rspKeys (fun k hk => by
      obtain ⟨conn, adu, hm⟩ := mem_rspKey.mp hk
      obtain ⟨x, hx, rfl, -⟩ := h.rspHolder _ _ _ hm
      exact List.mem_map_of_mem hx) x.key (List.mem_map_of_mem hx)
    (fun hk => hq (mem_rspKey.mp hk))
  simpa using this

/-- The queue never holds more ADUs than the places held. -/
theorem tcp_le_held (h : Inv c s) : s.tcp.length ≤ held s := by
  have := length_split s.tcp
  have := req_le h
  have := rsp_le h
  unfold held
  omega

/-- A slot whose reply is not queued leaves room in the queue for it. -/
theorem room_of_slot (h : Inv c s) {x : Slot} (hx : x ∈ s.slots)
    (hq : ¬∃ conn a, TcpOutput.response (some x.key) conn a ∈ s.tcp) :
    s.tcp.length < c.tcpLimit := by
  have := length_split s.tcp
  have := req_le h
  have := rsp_lt h hx hq
  have := h.places
  unfold held at *
  omega

/-- A client transaction that is not queued leaves room for its retry. -/
theorem room_of_pending (h : Inv c s) {p : Pending} (hp : p ∈ s.pending)
    (hq : p.phase ≠ .queued) : s.tcp.length < c.tcpLimit := by
  have := length_split s.tcp
  have := req_lt h hp hq
  have := rsp_le h
  have := h.places
  unfold held at *
  omega

/-- An idle stream operation leaves room for its next page. -/
theorem room_of_stream (h : Inv c s) {st : StreamSession} (hst : st ∈ s.streams)
    (idle : st.pending = false) : s.tcp.length < c.tcpLimit := by
  have := length_split s.tcp
  have := req_le h
  have := rsp_le h
  have := h.places
  have : 0 < (s.streams.filter (fun st => !st.pending)).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hst, by simp [idle]⟩)
  unfold held at *
  omega

/-! ## Step facts

`step_facts` shows every transition keeps `Inv`. It also records how the
output queue and the server slots change in one step, which the
satisfiability example uses for progress: the queue keeps a subsequence
of its old ADUs in order and appends new ones at the end; an ADU leaves
only when the work it carries is gone (`Gone`). -/

/-- An old ADU whose work is gone: a request whose transaction is no
longer queued, a slot reply whose slot is released, or a busy reply. -/
def Gone (t : State) : TcpOutput → Prop
  | .request k _ _ _ _ => ¬∃ p ∈ t.pending, p.key = k ∧ p.phase = .queued
  | .response (some k) _ _ => ¬∃ y ∈ t.slots, y.key = k
  | .response none _ _ => True

/-- An ADU a step appends: a fresh transaction's request, the retry of a
transaction ready to retry, a slot reply not yet queued, or a busy reply. -/
def NewOut (s : State) : TcpOutput → Prop
  | .request k _ _ _ _ => k = s.nextKey ∨ ∃ p ∈ s.pending, p.key = k ∧ p.phase = .retryReady
  | .response (some k) _ _ => ¬∃ conn a, TcpOutput.response (some k) conn a ∈ s.tcp
  | .response none _ _ => True

def TcpShape (s t : State) : Prop :=
  ∃ l extra, l.Sublist s.tcp ∧ t.tcp = l ++ extra ∧ (∀ x ∈ extra, NewOut s x) ∧
    ∀ x ∈ s.tcp, ¬Gone t x → x ∈ l

def SlotShape (s t : State) : Prop :=
  ∀ y ∈ t.slots, y ∈ s.slots ∨ y.key = s.nextKey ∨
    ∃ z ∈ s.slots, z.key = y.key ∧ ∃ q, z.phase = .executing q

def Facts (c : Config) (s t : State) : Prop := Inv c t ∧ TcpShape s t ∧ SlotShape s t

theorem TcpShape.same {s t : State} (h : t.tcp = s.tcp) : TcpShape s t :=
  ⟨s.tcp, [], List.Sublist.refl _, by simp [h], by simp, fun _ hx _ => hx⟩

theorem TcpShape.append {s t : State} (x : TcpOutput) (h : t.tcp = s.tcp ++ [x])
    (hx : NewOut s x) : TcpShape s t :=
  ⟨s.tcp, [x], List.Sublist.refl _, h, by simpa using hx, fun _ hy _ => hy⟩

theorem SlotShape.same {s t : State} (h : t.slots = s.slots) : SlotShape s t :=
  fun _ hy => Or.inl (h ▸ hy)

/-! ### List facts -/

theorem nodup_map_sublist {α β : Type} {l k : List α} (f : α → β) (h : l.Sublist k)
    (hk : (k.map f).Nodup) : (l.map f).Nodup := (h.map f).nodup hk

theorem nodup_filterMap_sublist {α β : Type} {l k : List α} (f : α → Option β) (h : l.Sublist k)
    (hk : (k.filterMap f).Nodup) : (l.filterMap f).Nodup := (h.filterMap f).nodup hk

theorem length_filter_sublist {α : Type} {l k : List α} (p : α → Bool) (h : l.Sublist k) :
    (l.filter p).length ≤ (k.filter p).length := (h.filter p).length_le

/-- Two members of a list with distinct keys mapping to one value of a
duplicate-free `filterMap` are the same. -/
theorem filterMap_inj {α β : Type} (f : α → Option β) :
    ∀ {l : List α} {x y : α} {b : β}, (l.filterMap f).Nodup → l.Nodup → x ∈ l → y ∈ l →
      f x = some b → f y = some b → x = y
  | [], _, _, _, _, _, hx, _, _, _ => by simp at hx
  | a :: l, x, y, b, hn, hl, hx, hy, fx, fy => by
    have hl' := List.nodup_cons.mp hl
    have hn' : (l.filterMap f).Nodup := by
      rw [List.filterMap_cons] at hn
      split at hn
      · exact hn
      · exact (List.nodup_cons.mp hn).2
    rcases List.mem_cons.mp hx with ex | xl <;> rcases List.mem_cons.mp hy with ey | yl
    · exact ex.trans ey.symm
    · exfalso
      subst ex
      rw [List.filterMap_cons, fx] at hn
      exact (List.nodup_cons.mp hn).1 (List.mem_filterMap.mpr ⟨y, yl, fy⟩)
    · exfalso
      subst ey
      rw [List.filterMap_cons, fy] at hn
      exact (List.nodup_cons.mp hn).1 (List.mem_filterMap.mpr ⟨x, xl, fx⟩)
    · exact filterMap_inj f hn' hl'.2 xl yl fx fy

/-- Mapping that changes only elements failing `P` into ones failing `P`
cannot add to the count; changing one that holds `P` lowers it. -/
theorem countP_map_le {α : Type} (P : α → Bool) (g : α → α) :
    ∀ (l : List α), (∀ x ∈ l, P (g x) = true → P x = true) →
      (l.map g).countP P ≤ l.countP P
  | [], _ => by simp
  | a :: l, h => by
    have ih := countP_map_le P g l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    rw [List.map_cons, List.countP_cons, List.countP_cons]
    by_cases hg : P (g a) = true
    · rw [ite_eq_left hg, ite_eq_left (ha hg)]; omega
    · rw [ite_eq_right hg]; split <;> omega

theorem countP_map_lt {α : Type} (P : α → Bool) (g : α → α) :
    ∀ (l : List α), (∀ x ∈ l, P (g x) = true → P x = true) →
      (∃ x ∈ l, P x = true ∧ P (g x) = false) → (l.map g).countP P < l.countP P
  | [], _, ⟨_, hx, _⟩ => by simp at hx
  | a :: l, h, ⟨x, hx, px, pgx⟩ => by
    have le := countP_map_le P g l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have ha := h a List.mem_cons_self
    rw [List.map_cons, List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with ex | xl
    · subst ex
      rw [ite_eq_left px, ite_eq_right (by simp [pgx])]; omega
    · have ih := countP_map_lt P g l (fun y hy => h y (List.mem_cons_of_mem _ hy)) ⟨x, xl, px, pgx⟩
      by_cases hg : P (g a) = true
      · rw [ite_eq_left hg, ite_eq_left (ha hg)]; omega
      · rw [ite_eq_right hg]; split <;> omega

/-- One extra element of the mapped count, at most, for a mapping that
changes only the element with a given unique key. -/
theorem countP_map_le_succ {α : Type} (P : α → Bool) (g : α → α) (key : α → Nat) (k : Nat) :
    ∀ (l : List α), (l.map key).Nodup → (∀ x ∈ l, key x ≠ k → g x = x) →
      (l.map g).countP P ≤ l.countP P + 1
  | [], _, _ => by simp
  | a :: l, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rw [List.map_cons, List.countP_cons, List.countP_cons]
    by_cases hk : key a = k
    · have rest : ∀ x ∈ l, g x = x := fun x hx => h x (List.mem_cons_of_mem _ hx)
        (fun e => hn.1 ⟨x, hx, e.trans hk.symm⟩)
      have : l.map g = l := by
        conv_rhs => rw [← List.map_id l]
        exact List.map_congr_left rest
      rw [this]
      split <;> split <;> omega
    · have ih := countP_map_le_succ P g key k l hn.2 (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rw [h a List.mem_cons_self hk]
      split <;> omega

/-! ### Initial state -/

theorem inv_initial (c : Config) (data : DataModel) : Inv c (initial data) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [initial, held, Open, FreeTid]

/-- `Inv` reads only keys, connections, transactions, streams, slots and
the output queue. -/
theorem Inv.congr {s t : State} (h : Inv c s) (hk : t.nextKey = s.nextKey)
    (hc : t.connections = s.connections) (hp : t.pending = s.pending)
    (hst : t.streams = s.streams) (hsl : t.slots = s.slots) (ht : t.tcp = s.tcp) : Inv c t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := s
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := t
  simp only at hk hc hp hst hsl ht
  subst hk hc hp hst hsl ht
  exact { h with }

theorem facts_frame {s t : State} (h : Inv c s) (hk : t.nextKey = s.nextKey)
    (hc : t.connections = s.connections) (hp : t.pending = s.pending)
    (hst : t.streams = s.streams) (hsl : t.slots = s.slots) (ht : t.tcp = s.tcp) : Facts c s t :=
  ⟨h.congr hk hc hp hst hsl ht, TcpShape.same ht, SlotShape.same hsl⟩

theorem open_congr {s t : State} (hc : t.connections = s.connections) {x : Nat} {role : Role}
    (h : Open s x role) : Open t x role := by
  unfold Open at *; rw [hc]; exact h

/-! ### Closing a connection [TCP 4.2.1.1-2] -/

theorem facts_close {s : State} (h : Inv c s) (conn : Nat) : Facts c s (close s conn) := by
  have openT : ∀ x role, x ≠ conn → Open s x role → Open (close s conn) x role := by
    rintro x role hx ⟨y, hy, rfl, hr, ho⟩
    exact ⟨y, List.mem_filter.mpr ⟨hy, by simpa using hx⟩, rfl, hr, ho⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact nodup_map_sublist _ List.filter_sublist h.pendingKeys
  · exact nodup_map_sublist _ List.filter_sublist h.slotKeys
  · exact nodup_map_sublist _ List.filter_sublist h.streamKeys
  · exact fun p hp => h.pendingFresh p (List.mem_filter.mp hp).1
  · exact fun p hp => h.slotFresh p (List.mem_filter.mp hp).1
  · exact fun p hp => h.streamFresh p (List.mem_filter.mp hp).1
  · intro x hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    exact openT _ _ (by simpa using hx2) (h.slotOpen x hx1)
  · intro x hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    exact openT _ _ (by simpa using hx2) (h.pendingOpen x hx1)
  · intro x hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    exact openT _ _ (by simpa using hx2) (h.streamOpen x hx1)
  · exact fun p hp q hq => h.tids p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq).1
  · exact (List.length_filter_le _ _).trans h.clients
  · have h1 := length_filter_sublist TcpOutput.unheld (List.filter_sublist (l := s.tcp)
      (p := fun x => x.connection != conn))
    have h2 := List.length_filter_le (fun x : Slot => x.connection != conn) s.slots
    have h3 := List.length_filter_le (fun x : Pending => x.connection != conn) s.pending
    have h4 := length_filter_sublist (fun st : StreamSession => !st.pending)
      (List.filter_sublist (l := s.streams) (p := fun x => x.connection != conn))
    have := h.places
    unfold held at *
    simp only [close]
    omega
  · intro k a cn r adu hm
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
    obtain ⟨p, hp, rfl, rfl, rfl, hq⟩ := h.reqHolder _ _ _ _ _ hm1
    exact ⟨p, List.mem_filter.mpr ⟨hp, by simpa [TcpOutput.connection] using hm2⟩, rfl, rfl, rfl, hq⟩
  · intro p hp hq
    obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
    obtain ⟨r, adu, hm⟩ := h.reqQueued p hp1 hq
    exact ⟨r, adu, List.mem_filter.mpr ⟨hm, by simpa [TcpOutput.connection] using hp2⟩⟩
  · exact nodup_filterMap_sublist _ List.filter_sublist h.reqKeys
  · intro k cn adu hm
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
    obtain ⟨x, hx, rfl, rfl⟩ := h.rspHolder _ _ _ hm1
    exact ⟨x, List.mem_filter.mpr ⟨hx, by simpa [TcpOutput.connection] using hm2⟩, rfl, rfl⟩
  · exact nodup_filterMap_sublist _ List.filter_sublist h.rspKeys
  · exact fun p hp k hk st hst =>
      h.streamLink p (List.mem_filter.mp hp).1 k hk st (List.mem_filter.mp hst).1
  · exact nodup_filterMap_sublist _ List.filter_sublist h.streamNodup
  · exact fun p hp => h.streamRef p (List.mem_filter.mp hp).1
  · refine ⟨(close s conn).tcp, [], List.filter_sublist, by simp, by simp, ?_⟩
    intro x hx hng
    refine List.mem_filter.mpr ⟨hx, ?_⟩
    by_contra hc
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hc
    apply hng
    cases x with
    | request k a cn r adu =>
      rintro ⟨p, hp, hk, -⟩
      obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
      obtain ⟨p0, hp0, hk0, -, hc0, -⟩ := h.reqHolder _ _ _ _ _ hx
      have := pending_unique h hp1 hp0 (hk.trans hk0.symm)
      subst this
      simp [TcpOutput.connection] at hc
      simp [hc0, hc] at hp2
    | response slot cn adu =>
      cases slot with
      | none => trivial
      | some k =>
        rintro ⟨y, hy, hk⟩
        obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
        obtain ⟨x0, hx0, hk0, hc0⟩ := h.rspHolder _ _ _ hx
        have := slot_unique h hy1 hx0 (hk.trans hk0.symm)
        subst this
        simp [TcpOutput.connection] at hc
        simp [hc0, hc] at hy2
  · exact fun y hy => Or.inl (List.mem_filter.mp hy).1

/-! ### Completing a client transaction [TCP 4.4.1.3] -/

/-- Retiring one transaction removes it and its unsent requests; the
streams change as the hypotheses allow. -/
theorem facts_retire_core {s t : State} (h : Inv c s) (p : Pending)
    (hk : t.nextKey = s.nextKey) (hc : t.connections = s.connections) (hsl : t.slots = s.slots)
    (hp : t.pending = s.pending.filter (fun x => x.key != p.key))
    (ht : t.tcp = s.tcp.filter (fun x => !x.forRequest p.key))
    (hstK : (t.streams.map StreamSession.key).Nodup)
    (hstF : ∀ x ∈ t.streams, x.key < s.nextKey)
    (hstO : ∀ x ∈ t.streams, Open s x.connection .client)
    (hidle : (t.streams.filter (fun st => !st.pending)).length + t.pending.length ≤
      (s.streams.filter (fun st => !st.pending)).length + s.pending.length)
    (hlink : ∀ q ∈ t.pending, ∀ k, q.stream = some k →
      ∀ st ∈ t.streams, st.key = k → st.pending = true) : Facts c s t := by
  have memP : ∀ q, q ∈ t.pending ↔ q ∈ s.pending ∧ q.key ≠ p.key := by
    intro q; rw [hp, List.mem_filter]; simp
  refine ⟨⟨?_, ?_, hstK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlink, ?_, ?_⟩, ?_, ?_⟩
  · rw [hp]; exact nodup_map_sublist _ List.filter_sublist h.pendingKeys
  · rw [hsl]; exact h.slotKeys
  · intro q hq; rw [hk]; exact h.pendingFresh q ((memP q).mp hq).1
  · intro x hx; rw [hk]; rw [hsl] at hx; exact h.slotFresh x hx
  · intro x hx; rw [hk]; exact hstF x hx
  · intro x hx; rw [hsl] at hx; exact open_congr hc (h.slotOpen x hx)
  · intro q hq; exact open_congr hc (h.pendingOpen q ((memP q).mp hq).1)
  · intro x hx; exact open_congr hc (hstO x hx)
  · intro q hq r hr; exact h.tids q ((memP q).mp hq).1 r ((memP r).mp hr).1
  · rw [hp]; exact (List.length_filter_le _ _).trans h.clients
  · have h1 : (t.tcp.filter TcpOutput.unheld).length ≤ (s.tcp.filter TcpOutput.unheld).length := by
      rw [ht]; exact length_filter_sublist _ List.filter_sublist
    have := h.places
    unfold held at *
    rw [hsl]
    omega
  · intro k a cn r adu hm
    rw [ht, List.mem_filter] at hm
    obtain ⟨p0, hp0, rfl, rfl, rfl, hq⟩ := h.reqHolder _ _ _ _ _ hm.1
    refine ⟨p0, (memP p0).mpr ⟨hp0, ?_⟩, rfl, rfl, rfl, hq⟩
    simpa [TcpOutput.forRequest] using hm.2
  · intro q hq hph
    obtain ⟨hq1, hq2⟩ := (memP q).mp hq
    obtain ⟨r, adu, hm⟩ := h.reqQueued q hq1 hph
    refine ⟨r, adu, ?_⟩
    rw [ht, List.mem_filter]
    exact ⟨hm, by simpa [TcpOutput.forRequest] using hq2⟩
  · rw [ht]; exact nodup_filterMap_sublist _ List.filter_sublist h.reqKeys
  · intro k cn adu hm
    rw [ht, List.mem_filter] at hm
    rw [hsl]
    exact h.rspHolder _ _ _ hm.1
  · rw [ht]; exact nodup_filterMap_sublist _ List.filter_sublist h.rspKeys
  · rw [hp]; exact nodup_filterMap_sublist _ List.filter_sublist h.streamNodup
  · intro q hq k hk'; rw [hk]; exact h.streamRef q ((memP q).mp hq).1 k hk'
  · refine ⟨t.tcp, [], by rw [ht]; exact List.filter_sublist, by simp, by simp, ?_⟩
    intro x hx hng
    rw [ht, List.mem_filter]
    refine ⟨hx, ?_⟩
    by_contra hf
    apply hng
    cases x with
    | request k a cn r adu =>
      simp only [TcpOutput.forRequest, Bool.not_eq_true', Bool.not_eq_false, beq_iff_eq] at hf
      subst hf
      rintro ⟨q, hq, hqk, -⟩
      exact ((memP q).mp hq).2 hqk
    | response slot cn adu => simp [TcpOutput.forRequest] at hf
  · exact SlotShape.same hsl

theorem facts_retire {s t : State} (h : Inv c s) (p : Pending)
    (hk : t.nextKey = s.nextKey) (hc : t.connections = s.connections) (hsl : t.slots = s.slots)
    (hp : t.pending = s.pending.filter (fun x => x.key != p.key))
    (ht : t.tcp = s.tcp.filter (fun x => !x.forRequest p.key))
    (hst : t.streams.Sublist s.streams) : Facts c s t := by
  apply facts_retire_core h p hk hc hsl hp ht
  · exact nodup_map_sublist _ hst h.streamKeys
  · exact fun x hx => h.streamFresh x (hst.subset hx)
  · exact fun x hx => h.streamOpen x (hst.subset hx)
  · have := length_filter_sublist (fun st : StreamSession => !st.pending) hst
    have : t.pending.length ≤ s.pending.length := by rw [hp]; exact List.length_filter_le _ _
    omega
  · intro q hq k hk' st hst'
    rw [hp, List.mem_filter] at hq
    exact h.streamLink q hq.1 k hk' st (hst.subset hst')

theorem facts_fail {s : State} (h : Inv c s) (p : Pending) (why : Failure) :
    Facts c s (failPending s p why) :=
  facts_retire h p rfl rfl rfl rfl rfl List.filter_sublist

/-- A positive page of a stream that has more to follow makes the stream
idle again; its one outstanding transaction is the one retired. -/
theorem facts_accept_more {s t : State} (h : Inv c s) {p : Pending} (hp : p ∈ s.pending)
    {key : Nat} (hpk : p.stream = some key) (g : StreamSession → StreamSession)
    (hgk : ∀ x, (g x).key = x.key) (hgc : ∀ x, (g x).connection = x.connection)
    (hgo : ∀ x, x.key ≠ key → g x = x)
    (hk : t.nextKey = s.nextKey) (hc : t.connections = s.connections) (hsl : t.slots = s.slots)
    (hpend : t.pending = s.pending.filter (fun x => x.key != p.key))
    (ht : t.tcp = s.tcp.filter (fun x => !x.forRequest p.key))
    (hst : t.streams = s.streams.map g) : Facts c s t := by
  have keysEq : (s.streams.map g).map StreamSession.key = s.streams.map StreamSession.key := by
    rw [List.map_map]; exact List.map_congr_left (fun x _ => hgk x)
  apply facts_retire_core h p hk hc hsl hpend ht
  · rw [hst, keysEq]; exact h.streamKeys
  · intro x hx
    rw [hst, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hgk]; exact h.streamFresh y hy
  · intro x hx
    rw [hst, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hgc]; exact h.streamOpen y hy
  · have h1 := countP_map_le_succ (fun st : StreamSession => !st.pending) g StreamSession.key key
      s.streams h.streamKeys (fun x _ hx => hgo x hx)
    have h2 : (s.pending.filter (fun x => x.key != p.key)).length < s.pending.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨p, hp, by simp⟩
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h1
    rw [hst, hpend]
    omega
  · intro q hq k hk' st hst' hstk
    rw [hpend, List.mem_filter] at hq
    rw [hst, List.mem_map] at hst'
    obtain ⟨y, hy, rfl⟩ := hst'
    rw [hgk] at hstk
    by_cases e : k = key
    · subst e
      exfalso
      have := filterMap_inj Pending.stream h.streamNodup (List.Nodup.of_map _ h.pendingKeys)
        hq.1 hp hk' hpk
      subst this
      simp at hq
    · rw [hgo y (by rw [hstk]; exact e)]
      exact h.streamLink q hq.1 k hk' y hy hstk

theorem facts_accept {s : State} (h : Inv c s) {p : Pending} (hp : p ∈ s.pending)
    (unit : Byte) (r : Response) : Facts c s (acceptResponse s p unit r) := by
  unfold acceptResponse
  dsimp only
  split
  · split
    · exact facts_retire h p rfl rfl rfl rfl rfl (List.Sublist.refl _)
    · split
      · refine facts_accept_more h hp (by assumption) _ ?_ ?_ ?_ rfl rfl rfl rfl rfl rfl
        · intro x; split <;> rfl
        · intro x; split <;> rfl
        · intro x hx; simp [hx]
      · exact facts_retire h p rfl rfl rfl rfl rfl List.filter_sublist
  · exact facts_retire h p rfl rfl rfl rfl rfl List.filter_sublist
  · exact facts_retire h p rfl rfl rfl rfl rfl (List.Sublist.refl _)

/-! ### New client transactions [TCP 4.4.1.2; APP 6.21] -/

theorem facts_newPending {s t : State} (h : Inv c s) (P : Pending) (conn : Nat) (tid : Fin 65536)
    (r : Nat) (adu : Envelope Request)
    (hk : t.nextKey = s.nextKey + 1) (hc : t.connections = s.connections) (hsl : t.slots = s.slots)
    (hp : t.pending = s.pending ++ [P])
    (ht : t.tcp = s.tcp ++ [.request P.key P.attempt P.connection r adu])
    (hPk : P.key = s.nextKey) (hPc : P.connection = conn) (hPt : P.tid = tid)
    (hPq : P.phase = .queued)
    (live : Open s conn .client) (fresh : FreeTid s conn tid) (room : s.pending.length < c.clientLimit)
    (hstK : (t.streams.map StreamSession.key).Nodup)
    (hstF : ∀ x ∈ t.streams, x.key < s.nextKey + 1)
    (hstO : ∀ x ∈ t.streams, Open s x.connection .client)
    (hplaces : (s.tcp.filter TcpOutput.unheld).length + s.slots.length + s.pending.length + 1 +
      (t.streams.filter (fun st => !st.pending)).length ≤ c.tcpLimit)
    (hlink : ∀ p ∈ s.pending, ∀ k, p.stream = some k →
      ∀ st ∈ t.streams, st.key = k → st.pending = true)
    (hlinkNew : ∀ k, P.stream = some k → ∀ st ∈ t.streams, st.key = k → st.pending = true)
    (hsnew : ∀ k, P.stream = some k → k ∉ s.pending.filterMap Pending.stream)
    (hsref : ∀ k, P.stream = some k → k < s.nextKey + 1) : Facts c s t := by
  have memP : ∀ q, q ∈ t.pending ↔ q ∈ s.pending ∨ q = P := by
    intro q; rw [hp]; simp
  have notOld : P.key ∉ s.pending.map Pending.key := by
    intro hm
    obtain ⟨q, hq, e⟩ := List.mem_map.mp hm
    have := h.pendingFresh q hq
    omega
  refine ⟨⟨?_, ?_, hstK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hp, List.map_append, List.nodup_append]
    refine ⟨h.pendingKeys, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb e
    exact notOld ha
  · rw [hsl]; exact h.slotKeys
  · intro q hq
    rw [hk]
    rcases (memP q).mp hq with hq | rfl
    · have := h.pendingFresh q hq; omega
    · omega
  · intro x hx; rw [hsl] at hx; rw [hk]; have := h.slotFresh x hx; omega
  · intro x hx; rw [hk]; exact hstF x hx
  · intro x hx; rw [hsl] at hx; exact open_congr hc (h.slotOpen x hx)
  · intro q hq
    rcases (memP q).mp hq with hq | rfl
    · exact open_congr hc (h.pendingOpen q hq)
    · rw [hPc]; exact open_congr hc live
  · intro x hx; exact open_congr hc (hstO x hx)
  · intro x hx z hz hzc hzk
    rcases (memP x).mp hx with hx | rfl <;> rcases (memP z).mp hz with hz | rfl
    · exact h.tids x hx z hz hzc hzk
    · rw [hPt]; exact fun e => fresh x hx (hPc ▸ hzc.symm) (by simp) e.symm
    · rw [hPt]; exact fresh z hz (hzc.trans hPc) (by simp)
    · exact absurd rfl hzk
  · rw [hp]; simp; omega
  · unfold held
    rw [ht, hsl, hp]
    simp [TcpOutput.unheld]
    omega
  · intro k a cn r' adu' hm
    rw [ht, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · obtain ⟨q, hq, hrest⟩ := h.reqHolder _ _ _ _ _ hm
      exact ⟨q, (memP q).mpr (Or.inl hq), hrest⟩
    · cases hm
      exact ⟨P, (memP P).mpr (Or.inr rfl), rfl, rfl, rfl, hPq⟩
  · intro q hq hph
    rcases (memP q).mp hq with hq | rfl
    · obtain ⟨r', adu', hm⟩ := h.reqQueued q hq hph
      exact ⟨r', adu', by rw [ht]; exact List.mem_append_left _ hm⟩
    · exact ⟨r, adu, by rw [ht]; simp⟩
  · rw [ht, List.filterMap_append, List.nodup_append]
    refine ⟨h.reqKeys, by simp [reqKey], ?_⟩
    intro a ha b hb e
    simp [reqKey] at hb
    subst hb e
    obtain ⟨a', cn, r', adu', hm⟩ := mem_reqKey.mp ha
    obtain ⟨q, hq, hqk, -⟩ := h.reqHolder _ _ _ _ _ hm
    exact notOld (List.mem_map.mpr ⟨q, hq, hqk⟩)
  · intro k cn adu' hm
    rw [ht, List.mem_append, List.mem_singleton] at hm
    rw [hsl]
    rcases hm with hm | hm
    · exact h.rspHolder _ _ _ hm
    · cases hm
  · have none : [TcpOutput.request P.key P.attempt P.connection r adu].filterMap rspKey = [] := rfl
    rw [ht, List.filterMap_append, none, List.append_nil]; exact h.rspKeys
  · intro q hq k hk' st hst
    rcases (memP q).mp hq with hq | rfl
    · exact hlink q hq k hk' st hst
    · exact hlinkNew k hk' st hst
  · rw [hp, List.filterMap_append, List.nodup_append]
    refine ⟨h.streamNodup, ?_, ?_⟩
    · cases hs : P.stream <;> simp [hs]
    · intro a ha b hb e
      cases hs : P.stream with
      | none => simp [hs] at hb
      | some k =>
        simp [hs] at hb
        subst hb e
        exact hsnew _ hs ha
  · intro q hq k hk'
    rcases (memP q).mp hq with hq | rfl
    · have := h.streamRef q hq k hk'; omega
    · have := hsref k hk'; omega
  · exact TcpShape.append _ ht (Or.inl hPk)
  · exact SlotShape.same hsl

theorem facts_submit {s : State} (h : Inv c s) (d conn : Nat) (tid : Fin 65536) (unit : Byte)
    (target : UnitTarget) (q : Request) (live : Open s conn .client)
    (room : s.pending.length < c.clientLimit ∧ TcpRoom c s) (fresh : FreeTid s conn tid) :
    Facts c s (submit c s d conn tid unit target q none) := by
  refine facts_newPending h _ conn tid _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl live fresh room.1
    h.streamKeys (fun x hx => by have := h.streamFresh x hx; omega) h.streamOpen ?_
    h.streamLink (by simp) (by simp) (by simp)
  have := room.2
  unfold TcpRoom held at this
  show _ + _ + _ + 1 + (s.streams.filter _).length ≤ _
  omega

theorem facts_startStream {s : State} (h : Inv c s) (d conn : Nat) (tid : Fin 65536)
    (unit : Byte) (target : UnitTarget) (code : ReadDevIdCode) (live : Open s conn .client)
    (room : s.pending.length < c.clientLimit ∧ TcpRoom c s) (fresh : FreeTid s conn tid) :
    Facts c s (submit c { s with streams := s.streams ++
        [⟨s.nextKey, d, conn, unit, target, code, 0, [], true⟩] }
      d conn tid unit target (.readDeviceIdentification code 0) (some s.nextKey)) := by
  have notOld : ∀ x ∈ s.streams, x.key ≠ s.nextKey := fun x hx e => by
    have := h.streamFresh x hx; omega
  refine facts_newPending h _ conn tid _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl live fresh room.1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ((s.streams ++ _).map StreamSession.key).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨h.streamKeys, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact notOld x hx (e.trans hb)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := h.streamFresh x hx; omega
    · simp at hx; subst hx; simp
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.streamOpen x hx
    · simp at hx; subst hx; exact live
  · have := room.2
    unfold TcpRoom held at this
    show _ + _ + _ + 1 + ((s.streams ++ _).filter _).length ≤ _
    simp only [List.filter_append, List.length_append]
    simp
    omega
  · intro p hp k hk' st hst hstk
    rcases List.mem_append.mp hst with hst | hst
    · exact h.streamLink p hp k hk' st hst hstk
    · simp at hst; subst hst
      have := h.streamRef p hp k hk'
      simp at hstk; omega
  · intro k hk' st hst hstk
    simp at hk'; subst hk'
    rcases List.mem_append.mp hst with hst | hst
    · exact absurd hstk (notOld st hst)
    · simp at hst; subst hst; rfl
  · intro k hk' hm
    simp at hk'; subst hk'
    obtain ⟨p, hp, hps⟩ := List.mem_filterMap.mp hm
    have := h.streamRef p hp _ hps
    omega
  · intro k hk'; simp at hk'; omega

theorem facts_continueStream {s : State} (h : Inv c s) (st : StreamSession) (tid : Fin 65536)
    (member : st ∈ s.streams) (idle : st.pending = false) (live : Open s st.connection .client)
    (room : s.pending.length < c.clientLimit) (fresh : FreeTid s st.connection tid) :
    Facts c s (submit c { s with streams := s.streams.map (fun x =>
        if x.key = st.key then { x with pending := true } else x) }
      st.demand st.connection tid st.unit st.target
      (.readDeviceIdentification st.code st.nextObject) (some st.key)) := by
  let g : StreamSession → StreamSession := fun x =>
    if x.key = st.key then { x with pending := true } else x
  have hgk : ∀ x, (g x).key = x.key := by intro x; simp only [g]; split <;> rfl
  have hgc : ∀ x, (g x).connection = x.connection := by intro x; simp only [g]; split <;> rfl
  have hgp : ∀ x, x.key = st.key → (g x).pending = true := by intro x hx; simp [g, hx]
  have hgo : ∀ x, x.key ≠ st.key → g x = x := by intro x hx; simp [g, hx]
  have memG : ∀ y, y ∈ s.streams.map g → ∃ x ∈ s.streams, g x = y := fun y hy => List.mem_map.mp hy
  refine facts_newPending h _ st.connection tid _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl live fresh
    room ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ((s.streams.map g).map StreamSession.key).Nodup
    rw [List.map_map]
    have : (StreamSession.key ∘ g) = StreamSession.key := funext hgk
    rw [this]; exact h.streamKeys
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := memG y hy
    rw [hgk]; have := h.streamFresh x hx; omega
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := memG y hy
    rw [hgc]; exact h.streamOpen x hx
  · have lt := countP_map_lt (fun x : StreamSession => !x.pending) g s.streams
      (fun x _ hx => by
        by_cases e : x.key = st.key
        · simp [hgp x e] at hx
        · rwa [hgo x e] at hx)
      ⟨st, member, by simp [idle], by simp [hgp st rfl]⟩
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at lt
    have := h.places
    unfold held at this
    show _ + _ + _ + 1 + ((s.streams.map g).filter _).length ≤ _
    omega
  · intro p hp k hk' y hy hyk
    obtain ⟨x, hx, rfl⟩ := memG y hy
    by_cases e : x.key = st.key
    · exact hgp x e
    · rw [hgo x e] at hyk ⊢
      exact h.streamLink p hp k hk' x hx hyk
  · intro k hk' y hy hyk
    simp at hk'; subst hk'
    obtain ⟨x, hx, rfl⟩ := memG y hy
    exact hgp x (by rw [hgk] at hyk; exact hyk)
  · intro k hk' hm
    simp at hk'; subst hk'
    obtain ⟨p, hp, hps⟩ := List.mem_filterMap.mp hm
    have := h.streamLink p hp _ hps st member rfl
    rw [idle] at this; cases this
  · intro k hk'; simp at hk'; subst hk'; have := h.streamFresh st member; omega

/-! ### Phase changes of client transactions [TCP 4.4.1.1] -/

/-- A change of transaction phases that keeps every identity and does not
move a transaction into or out of the queued phase. -/
theorem facts_phase {s t : State} (h : Inv c s) (f : Pending → Pending)
    (hk : t.nextKey = s.nextKey) (hc : t.connections = s.connections) (hsl : t.slots = s.slots)
    (hst : t.streams = s.streams) (ht : t.tcp = s.tcp) (hp : t.pending = s.pending.map f)
    (hf : ∀ x ∈ s.pending, (f x).key = x.key ∧ (f x).connection = x.connection ∧
      (f x).tid = x.tid ∧ (f x).attempt = x.attempt ∧ (f x).stream = x.stream ∧
      ((f x).phase = .queued ↔ x.phase = .queued)) : Facts c s t := by
  have memP : ∀ q, q ∈ t.pending ↔ ∃ x ∈ s.pending, f x = q := by
    intro q; rw [hp, List.mem_map]
  have keys : t.pending.map Pending.key = s.pending.map Pending.key := by
    rw [hp, List.map_map]; exact List.map_congr_left (fun x hx => (hf x hx).1)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    TcpShape.same ht, SlotShape.same hsl⟩
  · rw [keys]; exact h.pendingKeys
  · rw [hsl]; exact h.slotKeys
  · rw [hst]; exact h.streamKeys
  · intro q hq; obtain ⟨x, hx, rfl⟩ := (memP q).mp hq
    rw [hk, (hf x hx).1]; exact h.pendingFresh x hx
  · intro x hx; rw [hsl] at hx; rw [hk]; exact h.slotFresh x hx
  · intro x hx; rw [hst] at hx; rw [hk]; exact h.streamFresh x hx
  · intro x hx; rw [hsl] at hx; exact open_congr hc (h.slotOpen x hx)
  · intro q hq; obtain ⟨x, hx, rfl⟩ := (memP q).mp hq
    rw [(hf x hx).2.1]; exact open_congr hc (h.pendingOpen x hx)
  · intro x hx; rw [hst] at hx; exact open_congr hc (h.streamOpen x hx)
  · intro q hq z hz hzc hzk
    obtain ⟨x, hx, rfl⟩ := (memP q).mp hq
    obtain ⟨y, hy, rfl⟩ := (memP z).mp hz
    obtain ⟨xk, xc, xt, -⟩ := hf x hx
    obtain ⟨yk, yc, yt, -⟩ := hf y hy
    rw [yt, xt]
    exact h.tids x hx y hy (by rw [← yc, ← xc]; exact hzc) (by rw [← yk, ← xk]; exact hzk)
  · rw [hp, List.length_map]; exact h.clients
  · have := h.places; unfold held at *; rw [ht, hsl, hst, hp, List.length_map]; exact this
  · intro k a cn r adu hm
    rw [ht] at hm
    obtain ⟨x, hx, rfl, rfl, rfl, hq⟩ := h.reqHolder _ _ _ _ _ hm
    obtain ⟨xk, xc, -, xa, -, xq⟩ := hf x hx
    exact ⟨f x, (memP _).mpr ⟨x, hx, rfl⟩, xk, xa, xc, xq.mpr hq⟩
  · intro q hq hph
    obtain ⟨x, hx, rfl⟩ := (memP q).mp hq
    obtain ⟨xk, xc, -, xa, -, xq⟩ := hf x hx
    obtain ⟨r, adu, hm⟩ := h.reqQueued x hx (xq.mp hph)
    exact ⟨r, adu, by rw [ht, xk, xa, xc]; exact hm⟩
  · rw [ht]; exact h.reqKeys
  · intro k cn adu hm; rw [ht] at hm; rw [hsl]; exact h.rspHolder _ _ _ hm
  · rw [ht]; exact h.rspKeys
  · intro q hq k hk' st hst'
    obtain ⟨x, hx, rfl⟩ := (memP q).mp hq
    rw [(hf x hx).2.2.2.2.1] at hk'
    rw [hst] at hst'
    exact h.streamLink x hx k hk' st hst'
  · rw [hp, List.filterMap_map]
    rw [List.filterMap_congr (f := Pending.stream ∘ f) (g := Pending.stream) (fun x hx => (hf x hx).2.2.2.2.1)]
    exact h.streamNodup
  · intro q hq k hk'
    obtain ⟨x, hx, rfl⟩ := (memP q).mp hq
    rw [(hf x hx).2.2.2.2.1] at hk'
    rw [hk]; exact h.streamRef x hx k hk'

theorem facts_sendOk {s : State} (h : Inv c s) {p : Pending} (hp : p ∈ s.pending)
    (sending : p.phase = .sending) (deadline : Nat) :
    Facts c s { s with pending := s.pending.map (fun x => if x.key = p.key then
      { x with phase := .awaiting deadline } else x) } := by
  apply facts_phase h _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  intro x hx
  by_cases e : x.key = p.key
  · have := pending_unique h hx hp e
    subst this
    simp [sending]
  · simp [e]

/-- A retry re-queues a transaction that was ready to retry, with a new
attempt number and an identifier free on its connection [TCP 4.4.1.1-2]. -/
theorem facts_retry {s : State} (h : Inv c s) {p : Pending} (hp : p ∈ s.pending)
    (ready : p.phase = .retryReady) (tid : Fin 65536)
    (free : FreeTid s p.connection tid (some p.key)) : Facts c s (retryPending s p tid) := by
  let p' : Pending := { p with
    tid := tid, phase := .queued, attempt := p.attempt + 1
    everSent := if tid = p.tid then p.everSent else false }
  let f : Pending → Pending := fun x => if x.key = p.key then p' else x
  have uniq : ∀ x ∈ s.pending, x.key = p.key → x = p := fun x hx e => pending_unique h hx hp e
  have fp : f p = p' := by simp [f]
  have fo : ∀ x, x.key ≠ p.key → f x = x := by intro x hx; simp [f, hx]
  have fx : ∀ x ∈ s.pending, (f x).key = x.key ∧ (f x).connection = x.connection ∧
      (f x).stream = x.stream := by
    intro x hx
    by_cases e : x.key = p.key
    · have := uniq x hx e; subst this; rw [fp]; exact ⟨rfl, rfl, rfl⟩
    · rw [fo x e]; exact ⟨rfl, rfl, rfl⟩
  have hpend : (retryPending s p tid).pending = s.pending.map f := rfl
  have htcp : (retryPending s p tid).tcp = s.tcp ++ [requestOutput s p'] := rfl
  have memP : ∀ q, q ∈ (retryPending s p tid).pending ↔ ∃ x ∈ s.pending, f x = q := by
    intro q; rw [hpend, List.mem_map]
  have notOld : p.key ∉ s.tcp.filterMap reqKey := by
    intro hm
    obtain ⟨a, cn, r, adu, hm⟩ := mem_reqKey.mp hm
    obtain ⟨y, hy, hyk, -, -, hq⟩ := h.reqHolder _ _ _ _ _ hm
    rw [uniq y hy hyk, ready] at hq
    cases hq
  refine ⟨⟨?_, h.slotKeys, h.streamKeys, ?_, h.slotFresh, h.streamFresh, h.slotOpen, ?_,
    h.streamOpen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, SlotShape.same rfl⟩
  · rw [hpend, List.map_map]
    rw [List.map_congr_left (f := Pending.key ∘ f) (g := Pending.key) (fun x hx => (fx x hx).1)]
    exact h.pendingKeys
  · intro q hq; obtain ⟨x, hx, rfl⟩ := (memP q).mp hq
    rw [(fx x hx).1]; exact h.pendingFresh x hx
  · intro q hq; obtain ⟨x, hx, rfl⟩ := (memP q).mp hq
    rw [(fx x hx).2.1]; exact h.pendingOpen x hx
  · intro q hq z hz hzc hzk
    obtain ⟨x, hx, rfl⟩ := (memP q).mp hq
    obtain ⟨y, hy, rfl⟩ := (memP z).mp hz
    by_cases ex : x.key = p.key <;> by_cases ey : y.key = p.key
    · exact absurd (by rw [(fx y hy).1, (fx x hx).1, ex, ey]) hzk
    · have := uniq x hx ex; subst this
      rw [fp, fo y ey] at *
      exact free y hy hzc (by simpa using ey)
    · have := uniq y hy ey; subst this
      rw [fp, fo x ex] at *
      exact fun e => free x hx hzc.symm (by simpa using ex) e.symm
    · rw [fo x ex, fo y ey] at *
      exact h.tids x hx y hy hzc hzk
  · rw [hpend, List.length_map]; exact h.clients
  · have := h.places
    unfold held at *
    rw [htcp, hpend, List.length_map, List.filter_append]
    simp [requestOutput, TcpOutput.unheld]
    exact this
  · intro k a cn r adu hm
    rw [htcp, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · obtain ⟨y, hy, rfl, rfl, rfl, hq⟩ := h.reqHolder _ _ _ _ _ hm
      have ey : y.key ≠ p.key := fun e => by rw [uniq y hy e, ready] at hq; cases hq
      exact ⟨y, (memP y).mpr ⟨y, hy, fo y ey⟩, rfl, rfl, rfl, hq⟩
    · simp only [requestOutput] at hm
      cases hm
      exact ⟨p', (memP p').mpr ⟨p, hp, fp⟩, rfl, rfl, rfl, rfl⟩
  · intro q hq hph
    obtain ⟨x, hx, rfl⟩ := (memP q).mp hq
    by_cases ex : x.key = p.key
    · have := uniq x hx ex; subst this
      rw [fp]
      exact ⟨_, _, by rw [htcp]; exact List.mem_append_right _ (List.mem_singleton_self _)⟩
    · rw [fo x ex] at hph ⊢
      obtain ⟨r, adu, hm⟩ := h.reqQueued x hx hph
      exact ⟨r, adu, by rw [htcp]; exact List.mem_append_left _ hm⟩
  · rw [htcp, List.filterMap_append, List.nodup_append]
    refine ⟨h.reqKeys, by simp [requestOutput, reqKey], ?_⟩
    intro a ha b hb e
    simp [requestOutput, reqKey] at hb
    subst hb e
    exact notOld ha
  · intro k cn adu hm
    rw [htcp, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact h.rspHolder _ _ _ hm
    · simp [requestOutput] at hm
  · have none : [requestOutput s p'].filterMap rspKey = [] := rfl
    rw [htcp, List.filterMap_append, none, List.append_nil]; exact h.rspKeys
  · intro q hq k hk' st hst
    obtain ⟨x, hx, rfl⟩ := (memP q).mp hq
    rw [(fx x hx).2.2] at hk'
    exact h.streamLink x hx k hk' st hst
  · rw [hpend, List.filterMap_map]
    rw [List.filterMap_congr (f := Pending.stream ∘ f) (g := Pending.stream) (fun x hx => (fx x hx).2.2)]
    exact h.streamNodup
  · intro q hq k hk'
    obtain ⟨x, hx, rfl⟩ := (memP q).mp hq
    rw [(fx x hx).2.2] at hk'
    exact h.streamRef x hx k hk'
  · exact TcpShape.append _ htcp (Or.inr ⟨p, hp, rfl, ready⟩)

/-! ### Server transactions and replies [TCP 4.4.2] -/

/-- A busy reply takes a free place of its own [TCP 4.4.2.2]. -/
theorem facts_busy {s t : State} (h : Inv c s) (conn : Nat) (adu : Envelope Response)
    (hk : t.nextKey = s.nextKey) (hc : t.connections = s.connections) (hp : t.pending = s.pending)
    (hst : t.streams = s.streams) (hsl : t.slots = s.slots)
    (ht : t.tcp = s.tcp ++ [.response none conn adu]) (room : TcpRoom c s) : Facts c s t := by
  have base := h.congr (t := { t with tcp := s.tcp }) hk hc hp hst hsl rfl
  refine ⟨⟨base.pendingKeys, base.slotKeys, base.streamKeys, base.pendingFresh, base.slotFresh,
    base.streamFresh, base.slotOpen, base.pendingOpen, base.streamOpen, base.tids, base.clients,
    ?_, ?_, ?_, ?_, ?_, ?_, base.streamLink, base.streamNodup, base.streamRef⟩,
    TcpShape.append _ ht trivial, SlotShape.same hsl⟩
  · unfold TcpRoom held at room
    unfold held
    have one : [TcpOutput.response none conn adu].filter TcpOutput.unheld =
        [TcpOutput.response none conn adu] := rfl
    rw [ht, hsl, hp, hst, List.filter_append, one, List.length_append, List.length_singleton]
    omega
  · intro k a cn r adu' hm
    rw [ht, List.mem_append, List.mem_singleton] at hm
    rw [hp]
    rcases hm with hm | hm
    · exact h.reqHolder _ _ _ _ _ hm
    · cases hm
  · intro q hq hph
    rw [hp] at hq
    obtain ⟨r, adu', hm⟩ := h.reqQueued q hq hph
    exact ⟨r, adu', by rw [ht]; exact List.mem_append_left _ hm⟩
  · have none : [TcpOutput.response none conn adu].filterMap reqKey = [] := rfl
    rw [ht, List.filterMap_append, none, List.append_nil]; exact h.reqKeys
  · intro k cn adu' hm
    rw [ht, List.mem_append, List.mem_singleton] at hm
    rw [hsl]
    rcases hm with hm | hm
    · exact h.rspHolder _ _ _ hm
    · cases hm
  · have none : [TcpOutput.response none conn adu].filterMap rspKey = [] := rfl
    rw [ht, List.filterMap_append, none, List.append_nil]; exact h.rspKeys

/-- A new server transaction takes a free place [TCP 4.4.2.1-2]. -/
theorem facts_newSlot {s t : State} (h : Inv c s) (X : Slot)
    (hk : t.nextKey = s.nextKey + 1) (hc : t.connections = s.connections)
    (hp : t.pending = s.pending) (hst : t.streams = s.streams) (ht : t.tcp = s.tcp)
    (hsl : t.slots = s.slots ++ [X]) (hX : X.key = s.nextKey)
    (live : Open s X.connection .server) (room : TcpRoom c s) : Facts c s t := by
  have notOld : X.key ∉ s.slots.map Slot.key := by
    intro hm
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    have := h.slotFresh y hy
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hp]; exact h.pendingKeys
  · rw [hsl, List.map_append, List.nodup_append]
    refine ⟨h.slotKeys, by simp, ?_⟩
    intro a ha b hb e
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb e
    exact notOld ha
  · rw [hst]; exact h.streamKeys
  · intro q hq; rw [hp] at hq; rw [hk]; have := h.pendingFresh q hq; omega
  · intro x hx; rw [hsl, List.mem_append, List.mem_singleton] at hx; rw [hk]
    rcases hx with hx | rfl
    · have := h.slotFresh x hx; omega
    · omega
  · intro x hx; rw [hst] at hx; rw [hk]; have := h.streamFresh x hx; omega
  · intro x hx; rw [hsl, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact open_congr hc (h.slotOpen x hx)
    · exact open_congr hc live
  · intro q hq; rw [hp] at hq; exact open_congr hc (h.pendingOpen q hq)
  · intro x hx; rw [hst] at hx; exact open_congr hc (h.streamOpen x hx)
  · intro q hq z hz; rw [hp] at hq hz; exact h.tids q hq z hz
  · rw [hp]; exact h.clients
  · unfold TcpRoom held at room
    unfold held
    rw [ht, hsl, hp, hst, List.length_append]
    simp
    omega
  · intro k a cn r adu hm; rw [ht] at hm; rw [hp]; exact h.reqHolder _ _ _ _ _ hm
  · intro q hq hph; rw [hp] at hq; rw [ht]; exact h.reqQueued q hq hph
  · rw [ht]; exact h.reqKeys
  · intro k cn adu hm
    rw [ht] at hm
    obtain ⟨x, hx, hrest⟩ := h.rspHolder _ _ _ hm
    exact ⟨x, by rw [hsl]; exact List.mem_append_left _ hx, hrest⟩
  · rw [ht]; exact h.rspKeys
  · intro q hq k hk' st hst'; rw [hp] at hq; rw [hst] at hst'; exact h.streamLink q hq k hk' st hst'
  · rw [hp]; exact h.streamNodup
  · intro q hq k hk'; rw [hp] at hq; rw [hk]; have := h.streamRef q hq k hk'; omega
  · exact TcpShape.same ht
  · intro y hy
    rw [hsl, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact Or.inl hy
    · exact Or.inr (Or.inl hX)

/-- Completing a service changes only its slot's phase [TCP 4.4.2.3-5]. -/
theorem facts_slotMap {s t : State} (h : Inv c s) (g : Slot → Slot)
    (hk : t.nextKey = s.nextKey) (hc : t.connections = s.connections)
    (hp : t.pending = s.pending) (hst : t.streams = s.streams) (ht : t.tcp = s.tcp)
    (hsl : t.slots = s.slots.map g)
    (hg : ∀ x, (g x).key = x.key ∧ (g x).connection = x.connection)
    (hgs : ∀ x ∈ s.slots, g x = x ∨ ∃ z ∈ s.slots, z.key = x.key ∧ ∃ q, z.phase = .executing q) :
    Facts c s t := by
  have memS : ∀ y, y ∈ t.slots ↔ ∃ x ∈ s.slots, g x = y := by
    intro y; rw [hsl, List.mem_map]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hp]; exact h.pendingKeys
  · rw [hsl, List.map_map]
    rw [List.map_congr_left (f := Slot.key ∘ g) (g := Slot.key) (fun x _ => (hg x).1)]
    exact h.slotKeys
  · rw [hst]; exact h.streamKeys
  · intro q hq; rw [hp] at hq; rw [hk]; exact h.pendingFresh q hq
  · intro y hy; obtain ⟨x, hx, rfl⟩ := (memS y).mp hy
    rw [hk, (hg x).1]; exact h.slotFresh x hx
  · intro x hx; rw [hst] at hx; rw [hk]; exact h.streamFresh x hx
  · intro y hy; obtain ⟨x, hx, rfl⟩ := (memS y).mp hy
    rw [(hg x).2]; exact open_congr hc (h.slotOpen x hx)
  · intro q hq; rw [hp] at hq; exact open_congr hc (h.pendingOpen q hq)
  · intro x hx; rw [hst] at hx; exact open_congr hc (h.streamOpen x hx)
  · intro q hq z hz; rw [hp] at hq hz; exact h.tids q hq z hz
  · rw [hp]; exact h.clients
  · have := h.places; unfold held at *; rw [ht, hsl, hp, hst, List.length_map]; exact this
  · intro k a cn r adu hm; rw [ht] at hm; rw [hp]; exact h.reqHolder _ _ _ _ _ hm
  · intro q hq hph; rw [hp] at hq; rw [ht]; exact h.reqQueued q hq hph
  · rw [ht]; exact h.reqKeys
  · intro k cn adu hm
    rw [ht] at hm
    obtain ⟨x, hx, rfl, rfl⟩ := h.rspHolder _ _ _ hm
    exact ⟨g x, (memS _).mpr ⟨x, hx, rfl⟩, (hg x).1, (hg x).2⟩
  · rw [ht]; exact h.rspKeys
  · intro q hq k hk' st hst'; rw [hp] at hq; rw [hst] at hst'; exact h.streamLink q hq k hk' st hst'
  · rw [hp]; exact h.streamNodup
  · intro q hq k hk'; rw [hp] at hq; rw [hk]; exact h.streamRef q hq k hk'
  · exact TcpShape.same ht
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (memS y).mp hy
    rcases hgs x hx with e | ⟨z, hz, hzk, hzq⟩
    · rw [e]; exact Or.inl hx
    · exact Or.inr (Or.inr ⟨z, hz, by rw [hzk, (hg x).1], hzq⟩)

theorem facts_finish {s : State} (h : Inv c s) {slot : Slot} {q : Request}
    (waiting : Waiting s slot q) (m : DataModel) (r : Response) :
    Facts c s (finish s slot m r) := by
  apply facts_slotMap h _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  · intro x; split <;> exact ⟨rfl, rfl⟩
  · intro x hx
    by_cases e : x.key = slot.key
    · exact Or.inr ⟨slot, waiting.1, e.symm, q, waiting.2.1⟩
    · exact Or.inl (by simp [e])

/-- Queuing a ready reply uses the place its slot holds [TCP 4.4.2.5]. -/
theorem facts_queueResponse {s : State} (h : Inv c s) {slot : Slot} (member : slot ∈ s.slots)
    (notQueued : ¬∃ conn a, TcpOutput.response (some slot.key) conn a ∈ s.tcp)
    (adu : Envelope Response) :
    Facts c s { s with tcp := s.tcp ++ [.response (some slot.key) slot.connection adu] } := by
  have ht : ({ s with tcp := s.tcp ++ [.response (some slot.key) slot.connection adu] } : State).tcp =
      s.tcp ++ [.response (some slot.key) slot.connection adu] := rfl
  refine ⟨⟨h.pendingKeys, h.slotKeys, h.streamKeys, h.pendingFresh, h.slotFresh, h.streamFresh,
    h.slotOpen, h.pendingOpen, h.streamOpen, h.tids, h.clients, ?_, ?_, ?_, ?_, ?_, ?_,
    h.streamLink, h.streamNodup, h.streamRef⟩, TcpShape.append _ ht notQueued, SlotShape.same rfl⟩
  · have := h.places
    unfold held at *
    rw [ht, List.filter_append]
    simp [TcpOutput.unheld]
    exact this
  · intro k a cn r adu' hm
    rw [ht, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact h.reqHolder _ _ _ _ _ hm
    · cases hm
  · intro q hq hph
    obtain ⟨r, adu', hm⟩ := h.reqQueued q hq hph
    exact ⟨r, adu', by rw [ht]; exact List.mem_append_left _ hm⟩
  · have none : [TcpOutput.response (some slot.key) slot.connection adu].filterMap reqKey = [] := rfl
    rw [ht, List.filterMap_append, none, List.append_nil]; exact h.reqKeys
  · intro k cn adu' hm
    rw [ht, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact h.rspHolder _ _ _ hm
    · cases hm; exact ⟨slot, member, rfl, rfl⟩
  · rw [ht, List.filterMap_append, List.nodup_append]
    refine ⟨h.rspKeys, by simp [rspKey], ?_⟩
    intro a ha b hb e
    simp [rspKey] at hb
    subst hb e
    exact notQueued (mem_rspKey.mp ha)

/-! ### Connection establishment [TCP 4.2.1] -/

theorem facts_opened {s : State} (h : Inv c s) (x : Connection) (n : Nat) :
    Facts c s { s with nextConnection := n, connections := s.connections ++ [x] } := by
  have up : ∀ conn role, Open s conn role →
      Open { s with nextConnection := n, connections := s.connections ++ [x] } conn role := by
    rintro conn role ⟨y, hy, rfl, hr, ho⟩
    exact ⟨y, List.mem_append_left _ hy, rfl, hr, ho⟩
  refine ⟨⟨h.pendingKeys, h.slotKeys, h.streamKeys, h.pendingFresh, h.slotFresh, h.streamFresh,
    fun y hy => up _ _ (h.slotOpen y hy), fun y hy => up _ _ (h.pendingOpen y hy),
    fun y hy => up _ _ (h.streamOpen y hy), h.tids, h.clients, h.places, h.reqHolder,
    h.reqQueued, h.reqKeys, h.rspHolder, h.rspKeys, h.streamLink, h.streamNodup, h.streamRef⟩,
    TcpShape.same rfl, SlotShape.same rfl⟩

/-! ### Handing the queue head to TCP management [TCP 4.4.1.1, 4.4.2.5] -/

theorem drainTcp_tcp (s : State) : (drainTcp s).2.tcp = s.tcp.tail := by
  unfold drainTcp
  split
  · next hq => simp [hq]
  · next out rest hq =>
    simp only [hq, List.tail_cons]
    split <;> rfl

theorem facts_drainReq {s t : State} (h : Inv c s) {key attempt cn r : Nat}
    {adu : Envelope Request} {rest : List TcpOutput}
    (hq : s.tcp = .request key attempt cn r adu :: rest)
    (hk : t.nextKey = s.nextKey) (hc : t.connections = s.connections)
    (hst : t.streams = s.streams) (hsl : t.slots = s.slots) (ht : t.tcp = rest)
    (hp : t.pending = s.pending.map (fun p => if p.key = key ∧ p.attempt = attempt then
      { p with phase := .sending, everSent := true } else p)) : Facts c s t := by
  let f : Pending → Pending := fun p => if p.key = key ∧ p.attempt = attempt then
      { p with phase := .sending, everSent := true } else p
  obtain ⟨p0, hp0, hk0, ha0, -, hq0⟩ := h.reqHolder key attempt cn r adu (by rw [hq]; simp)
  have uniq : ∀ x ∈ s.pending, x.key = key → x = p0 := fun x hx e =>
    pending_unique h hx hp0 (e.trans hk0.symm)
  have fx : ∀ x ∈ s.pending, (f x).key = x.key ∧ (f x).connection = x.connection ∧
      (f x).tid = x.tid ∧ (f x).attempt = x.attempt ∧ (f x).stream = x.stream := by
    intro x hx; simp only [f]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have memP : ∀ q, q ∈ t.pending ↔ ∃ x ∈ s.pending, f x = q := by
    intro q; rw [hp, List.mem_map]
  have restKeys : key ∉ rest.filterMap reqKey := by
    have := h.reqKeys
    rw [hq, List.filterMap_cons] at this
    exact (List.nodup_cons.mp this).1
  have sentP0 : (f p0).phase = .sending := by simp [f, hk0, ha0]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hp, List.map_map]
    rw [List.map_congr_left (f := Pending.key ∘ f) (g := Pending.key) (fun x hx => (fx x hx).1)]
    exact h.pendingKeys
  · rw [hsl]; exact h.slotKeys
  · rw [hst]; exact h.streamKeys
  · intro q hq'; obtain ⟨x, hx, rfl⟩ := (memP q).mp hq'
    rw [hk, (fx x hx).1]; exact h.pendingFresh x hx
  · intro x hx; rw [hsl] at hx; rw [hk]; exact h.slotFresh x hx
  · intro x hx; rw [hst] at hx; rw [hk]; exact h.streamFresh x hx
  · intro x hx; rw [hsl] at hx; exact open_congr hc (h.slotOpen x hx)
  · intro q hq'; obtain ⟨x, hx, rfl⟩ := (memP q).mp hq'
    rw [(fx x hx).2.1]; exact open_congr hc (h.pendingOpen x hx)
  · intro x hx; rw [hst] at hx; exact open_congr hc (h.streamOpen x hx)
  · intro q hq' z hz hzc hzk
    obtain ⟨x, hx, rfl⟩ := (memP q).mp hq'
    obtain ⟨y, hy, rfl⟩ := (memP z).mp hz
    obtain ⟨xk, xc, xt, -⟩ := fx x hx
    obtain ⟨yk, yc, yt, -⟩ := fx y hy
    rw [yt, xt]
    exact h.tids x hx y hy (by rw [← yc, ← xc]; exact hzc) (by rw [← yk, ← xk]; exact hzk)
  · rw [hp, List.length_map]; exact h.clients
  · have := h.places
    unfold held at *
    rw [hq, List.filter_cons] at this
    simp only [TcpOutput.unheld] at this
    rw [ht, hsl, hst, hp, List.length_map]
    simpa using this
  · intro k a cn' r' adu' hm
    rw [ht] at hm
    have hm' : TcpOutput.request k a cn' r' adu' ∈ s.tcp := by rw [hq]; exact List.mem_cons_of_mem _ hm
    obtain ⟨y, hy, rfl, rfl, rfl, hqy⟩ := h.reqHolder _ _ _ _ _ hm'
    have ey : y.key ≠ key := fun e => restKeys (by rw [← e]; exact mem_reqKey.mpr ⟨_, _, _, _, hm⟩)
    have : f y = y := by simp [f, ey]
    exact ⟨y, (memP y).mpr ⟨y, hy, this⟩, rfl, rfl, rfl, hqy⟩
  · intro q hq' hph
    obtain ⟨x, hx, rfl⟩ := (memP q).mp hq'
    by_cases e : x.key = key ∧ x.attempt = attempt
    · have : (f x).phase = .sending := by simp [f, e]
      rw [this] at hph; cases hph
    · have fxx : f x = x := by simp [f, e]
      rw [fxx] at hph ⊢
      obtain ⟨r'', adu'', hm⟩ := h.reqQueued x hx hph
      rw [hq] at hm
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm; exact absurd ⟨rfl, rfl⟩ e
      · exact ⟨r'', adu'', by rw [ht]; exact hm⟩
  · rw [ht]; exact nodup_filterMap_sublist _ (by rw [hq]; exact List.sublist_cons_self _ _) h.reqKeys
  · intro k cn' adu' hm
    rw [ht] at hm; rw [hsl]
    exact h.rspHolder _ _ _ (by rw [hq]; exact List.mem_cons_of_mem _ hm)
  · rw [ht]; exact nodup_filterMap_sublist _ (by rw [hq]; exact List.sublist_cons_self _ _) h.rspKeys
  · intro q hq' k hk' st hst'
    obtain ⟨x, hx, rfl⟩ := (memP q).mp hq'
    rw [(fx x hx).2.2.2.2] at hk'
    rw [hst] at hst'
    exact h.streamLink x hx k hk' st hst'
  · rw [hp, List.filterMap_map]
    rw [List.filterMap_congr (f := Pending.stream ∘ f) (g := Pending.stream)
      (fun x hx => (fx x hx).2.2.2.2)]
    exact h.streamNodup
  · intro q hq' k hk'
    obtain ⟨x, hx, rfl⟩ := (memP q).mp hq'
    rw [(fx x hx).2.2.2.2] at hk'
    rw [hk]; exact h.streamRef x hx k hk'
  · refine ⟨rest, [], by rw [hq]; exact List.sublist_cons_self _ _, by simp [ht], by simp, ?_⟩
    intro x hx hng
    rw [hq] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exfalso
      apply hng
      rintro ⟨q, hq', hqk, hqq⟩
      obtain ⟨y, hy, rfl⟩ := (memP q).mp hq'
      rw [(fx y hy).1] at hqk
      have := uniq y hy hqk
      subst this
      rw [sentP0] at hqq
      cases hqq
    · exact hx
  · exact SlotShape.same hsl

theorem facts_drainRsp {s t : State} (h : Inv c s) {key cn : Nat} {adu : Envelope Response}
    {rest : List TcpOutput} (hq : s.tcp = .response (some key) cn adu :: rest)
    (hk : t.nextKey = s.nextKey) (hc : t.connections = s.connections)
    (hp : t.pending = s.pending) (hst : t.streams = s.streams) (ht : t.tcp = rest)
    (hsl : t.slots = s.slots.filter (fun x => x.key != key)) : Facts c s t := by
  have restKeys : key ∉ rest.filterMap rspKey := by
    have := h.rspKeys
    rw [hq, List.filterMap_cons] at this
    exact (List.nodup_cons.mp this).1
  have sub : rest.Sublist s.tcp := by rw [hq]; exact List.sublist_cons_self _ _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hp]; exact h.pendingKeys
  · rw [hsl]; exact nodup_map_sublist _ List.filter_sublist h.slotKeys
  · rw [hst]; exact h.streamKeys
  · intro q hq'; rw [hp] at hq'; rw [hk]; exact h.pendingFresh q hq'
  · intro x hx; rw [hsl, List.mem_filter] at hx; rw [hk]; exact h.slotFresh x hx.1
  · intro x hx; rw [hst] at hx; rw [hk]; exact h.streamFresh x hx
  · intro x hx; rw [hsl, List.mem_filter] at hx; exact open_congr hc (h.slotOpen x hx.1)
  · intro q hq'; rw [hp] at hq'; exact open_congr hc (h.pendingOpen q hq')
  · intro x hx; rw [hst] at hx; exact open_congr hc (h.streamOpen x hx)
  · intro q hq' z hz; rw [hp] at hq' hz; exact h.tids q hq' z hz
  · rw [hp]; exact h.clients
  · have := h.places
    have hl := List.length_filter_le (fun x : Slot => x.key != key) s.slots
    unfold held at *
    rw [hq, List.filter_cons] at this
    simp only [TcpOutput.unheld] at this
    rw [ht, hsl, hst, hp]
    simp only [Bool.false_eq_true, ite_false] at this
    omega
  · intro k a cn' r' adu' hm; rw [ht] at hm; rw [hp]; exact h.reqHolder _ _ _ _ _ (sub.subset hm)
  · intro q hq' hph
    rw [hp] at hq'
    obtain ⟨r'', adu'', hm⟩ := h.reqQueued q hq' hph
    rw [hq] at hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm
    · exact ⟨r'', adu'', by rw [ht]; exact hm⟩
  · rw [ht]; exact nodup_filterMap_sublist _ sub h.reqKeys
  · intro k cn' adu' hm
    rw [ht] at hm
    obtain ⟨x, hx, hxk, hxc⟩ := h.rspHolder _ _ _ (sub.subset hm)
    have ek : k ≠ key := fun e => restKeys (by rw [← e]; exact mem_rspKey.mpr ⟨_, _, hm⟩)
    exact ⟨x, by rw [hsl, List.mem_filter]; exact ⟨hx, by simp [hxk, ek]⟩, hxk, hxc⟩
  · rw [ht]; exact nodup_filterMap_sublist _ sub h.rspKeys
  · intro q hq' k hk' st hst'; rw [hp] at hq'; rw [hst] at hst'; exact h.streamLink q hq' k hk' st hst'
  · rw [hp]; exact h.streamNodup
  · intro q hq' k hk'; rw [hp] at hq'; rw [hk]; exact h.streamRef q hq' k hk'
  · refine ⟨rest, [], sub, by simp [ht], by simp, ?_⟩
    intro x hx hng
    rw [hq] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exfalso
      apply hng
      rintro ⟨y, hy, hyk⟩
      rw [hsl, List.mem_filter] at hy
      simp [hyk] at hy
    · exact hx
  · intro y hy; rw [hsl, List.mem_filter] at hy; exact Or.inl hy.1

theorem facts_drainBusy {s t : State} (h : Inv c s) {cn : Nat} {adu : Envelope Response}
    {rest : List TcpOutput} (hq : s.tcp = .response none cn adu :: rest)
    (hk : t.nextKey = s.nextKey) (hc : t.connections = s.connections)
    (hp : t.pending = s.pending) (hst : t.streams = s.streams) (hsl : t.slots = s.slots)
    (ht : t.tcp = rest) : Facts c s t := by
  have sub : rest.Sublist s.tcp := by rw [hq]; exact List.sublist_cons_self _ _
  have base := h.congr (t := { t with tcp := s.tcp }) hk hc hp hst hsl rfl
  refine ⟨⟨base.pendingKeys, base.slotKeys, base.streamKeys, base.pendingFresh, base.slotFresh,
    base.streamFresh, base.slotOpen, base.pendingOpen, base.streamOpen, base.tids, base.clients,
    ?_, ?_, ?_, ?_, ?_, ?_, base.streamLink, base.streamNodup, base.streamRef⟩, ?_,
    SlotShape.same hsl⟩
  · have := h.places
    unfold held at *
    rw [hq, List.filter_cons] at this
    simp only [TcpOutput.unheld, ite_true, List.length_cons] at this
    rw [ht, hsl, hst, hp]
    omega
  · intro k a cn' r' adu' hm; rw [ht] at hm; rw [hp]; exact h.reqHolder _ _ _ _ _ (sub.subset hm)
  · intro q hq' hph
    rw [hp] at hq'
    obtain ⟨r'', adu'', hm⟩ := h.reqQueued q hq' hph
    rw [hq] at hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm
    · exact ⟨r'', adu'', by rw [ht]; exact hm⟩
  · rw [ht]; exact nodup_filterMap_sublist _ sub h.reqKeys
  · intro k cn' adu' hm; rw [ht] at hm; rw [hsl]; exact h.rspHolder _ _ _ (sub.subset hm)
  · rw [ht]; exact nodup_filterMap_sublist _ sub h.rspKeys
  · refine ⟨rest, [], sub, by simp [ht], by simp, ?_⟩
    intro x hx hng
    rw [hq] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd trivial hng
    · exact hx

theorem facts_drain {s : State} (h : Inv c s) : Facts c s (drainTcp s).2 := by
  cases hq : s.tcp with
  | nil =>
    have : (drainTcp s).2 = s := by simp [drainTcp, hq]
    rw [this]; exact facts_frame h rfl rfl rfl rfl rfl rfl
  | cons out rest =>
    cases out with
    | request key attempt cn r adu =>
      exact facts_drainReq h hq (by simp [drainTcp, hq]) (by simp [drainTcp, hq])
        (by simp [drainTcp, hq]) (by simp [drainTcp, hq]) (by simp [drainTcp, hq])
        (by simp [drainTcp, hq])
    | response slot cn adu =>
      cases slot with
      | none =>
        exact facts_drainBusy h hq (by simp [drainTcp, hq]) (by simp [drainTcp, hq])
          (by simp [drainTcp, hq]) (by simp [drainTcp, hq]) (by simp [drainTcp, hq])
          (by simp [drainTcp, hq])
      | some key =>
        exact facts_drainRsp h hq (by simp [drainTcp, hq]) (by simp [drainTcp, hq])
          (by simp [drainTcp, hq]) (by simp [drainTcp, hq]) (by simp [drainTcp, hq])
          (by simp [drainTcp, hq])

/-! ### Time [TCP 4.4.1.1, 4.4.1.4] -/

theorem gone_mono {s t : State} {x : TcpOutput}
    (hp : ∀ p ∈ t.pending, p.phase = .queued → ∃ y ∈ s.pending, y.key = p.key ∧ y.phase = .queued)
    (hsl : ∀ y ∈ t.slots, ∃ z ∈ s.slots, z.key = y.key) (hg : Gone s x) : Gone t x := by
  cases x with
  | request k a cn r adu =>
    rintro ⟨p, hp', hk, hq⟩
    obtain ⟨y, hy, hyk, hyq⟩ := hp p hp' hq
    exact hg ⟨y, hy, hyk.trans hk, hyq⟩
  | response slot cn adu =>
    cases slot with
    | none => trivial
    | some k =>
      rintro ⟨y, hy, hk⟩
      obtain ⟨z, hz, hzk⟩ := hsl y hy
      exact hg ⟨z, hz, hzk.trans hk⟩

/-- What holds while `tick` expires the timers one transaction at a time. -/
structure TickInv (c : Config) (s0 base : State) (rest : List Pending) : Prop where
  inv : Inv c base
  sub : base.tcp.Sublist s0.tcp
  kept : ∀ x ∈ s0.tcp, ¬Gone base x → x ∈ base.tcp
  slots : base.slots = s0.slots
  nextKey : base.nextKey = s0.nextKey
  same : ∀ q ∈ rest, ∀ x ∈ base.pending, x.key = q.key → x = q
  keys : (rest.map Pending.key).Nodup

theorem TickInv.step {s0 base : State} {q : Pending} {rest : List Pending} (now : Nat)
    (h : TickInv c s0 base (q :: rest)) : TickInv c s0 (expireOne now base q) rest := by
  have keysQ := List.nodup_cons.mp (by simpa using h.keys : (q.key :: rest.map Pending.key).Nodup)
  unfold expireOne
  split
  · next deadline hph =>
    split
    · split
      · -- the last attempt expires: the transaction fails
        have f := facts_fail h.inv q .timeout
        obtain ⟨l, extra, -, hl, -, hkeep⟩ := f.2.1
        refine ⟨f.1, (List.filter_sublist).trans h.sub, ?_, h.slots, h.nextKey, ?_, keysQ.2⟩
        · intro x hx hng
          have hng' : ¬Gone base x := fun hg => hng (gone_mono
            (fun p hp hpq => ⟨p, (List.mem_filter.mp hp).1, rfl, hpq⟩)
            (fun y hy => ⟨y, hy, rfl⟩) hg)
          have := hkeep x (h.kept x hx hng') hng
          rw [hl]; exact List.mem_append_left _ this
        · intro q' hq' x hx e
          exact h.same q' (List.mem_cons_of_mem _ hq') x (List.mem_filter.mp hx).1 e
      · -- a retry becomes ready
        let f : Pending → Pending := fun x => if x.key = q.key then
          { x with phase := .retryReady, retriesLeft := q.retriesLeft - 1 } else x
        have hf : ∀ x ∈ base.pending, (f x).key = x.key ∧ (f x).connection = x.connection ∧
            (f x).tid = x.tid ∧ (f x).attempt = x.attempt ∧ (f x).stream = x.stream ∧
            ((f x).phase = .queued ↔ x.phase = .queued) := by
          intro x hx
          by_cases e : x.key = q.key
          · have := h.same q List.mem_cons_self x hx e
            subst this
            simp [f, hph]
          · simp [f, e]
        have fa := facts_phase (t := { base with pending := base.pending.map f }) h.inv f
          (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hf
        refine ⟨fa.1, h.sub, ?_, h.slots, h.nextKey, ?_, keysQ.2⟩
        · intro x hx hng
          refine h.kept x hx (fun hg => hng (gone_mono (s := base) ?_ (fun y hy => ⟨y, hy, rfl⟩) hg))
          intro p hp hpq
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
          exact ⟨y, hy, (hf y hy).1.symm, (hf y hy).2.2.2.2.2.mp hpq⟩
        · intro q' hq' x hx e
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          have ne : q'.key ≠ q.key := fun e' => keysQ.1 (e' ▸ List.mem_map_of_mem hq')
          have ey : y.key ≠ q.key := fun e' => ne (by rw [← e, (hf y hy).1, e'])
          have : f y = y := by simp [f, ey]
          have e' : y.key = q'.key := by rw [← (hf y hy).1]; exact e
          show f y = q'
          rw [this]
          exact h.same q' (List.mem_cons_of_mem _ hq') y hy e'
    · exact ⟨h.inv, h.sub, h.kept, h.slots, h.nextKey,
        fun q' hq' => h.same q' (List.mem_cons_of_mem _ hq'), keysQ.2⟩
  · exact ⟨h.inv, h.sub, h.kept, h.slots, h.nextKey,
      fun q' hq' => h.same q' (List.mem_cons_of_mem _ hq'), keysQ.2⟩

theorem TickInv.fold {s0 : State} (now : Nat) :
    ∀ (rest : List Pending) (base : State), TickInv c s0 base rest →
      TickInv c s0 (rest.foldl (expireOne now) base) []
  | [], _, h => h
  | _ :: rest, _, h => TickInv.fold now rest _ (h.step now)

theorem facts_tick {s : State} (h : Inv c s) (delta : Nat) : Facts c s (tick s delta) := by
  have start : TickInv c s { s with now := s.now + delta } s.pending :=
    ⟨h.congr rfl rfl rfl rfl rfl rfl, List.Sublist.refl _, fun _ hx _ => hx, rfl, rfl,
      fun q hq x hx e => pending_unique h hx hq e, h.pendingKeys⟩
  have fin := TickInv.fold (s.now + delta) s.pending _ start
  refine ⟨fin.inv, ⟨(tick s delta).tcp, [], fin.sub, by simp, by simp, fin.kept⟩, ?_⟩
  exact SlotShape.same fin.slots

/-! ### Every transition -/

theorem step_facts {s t : State} {i : Input} {o : Observation} (ht : Transition c s i o t)
    (h : Inv c s) : Facts c s t := by
  cases ht with
  | opened => exact facts_opened h _ _
  | close conn => exact facts_close h conn
  | submit d conn tid unit target q live _ _ _ _ room fresh =>
    exact facts_submit h d conn tid unit target q live room fresh
  | invalid => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | full => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | submitClosed => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | startStream d conn tid unit target code live _ _ room fresh =>
    exact facts_startStream h d conn tid unit target code live room fresh
  | streamFull => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | streamClosed => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | streamInvalid => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | continueStream st tid member idle live room fresh =>
    exact facts_continueStream h st tid member idle live room.1 fresh
  | retry p tid member ready _ free _ => exact facts_retry h member ready tid free
  | sendOk p member sending => exact facts_sendOk h member sending _
  | sendFailed p => exact facts_fail h p _
  | staleSendResult => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | tick delta => exact facts_tick h delta
  | wrongProtocol => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | closedIndication => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | unusableDiscard => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | busyDecoded conn _ _ _ _ _ _ room =>
    exact facts_busy h conn _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) room
  | busyRejected conn _ _ _ _ _ _ _ room =>
    exact facts_busy h conn _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) room
  | busySerial conn _ _ _ _ _ _ room =>
    exact facts_busy h conn _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) room
  | busyInvalid conn _ _ _ _ _ _ room =>
    exact facts_busy h conn _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) room
  | invalidFunction _ _ _ _ live _ _ room =>
    exact facts_newSlot h _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by exact live) room
  | serialOnly _ _ _ _ live _ _ room =>
    exact facts_newSlot h _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by exact live) room
  | unsupported _ _ _ _ live _ _ _ room =>
    exact facts_newSlot h _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by exact live) room
  | rejectedUnsupported _ _ _ _ _ _ live _ _ room =>
    exact facts_newSlot h _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by exact live) room
  | rejected _ _ _ _ _ _ _ live _ _ _ room =>
    exact facts_newSlot h _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by exact live) room
  | accept _ _ _ _ live _ _ _ _ room =>
    exact facts_newSlot h _ (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by exact live) room
  | addressError _ _ waiting => exact facts_finish h waiting _ _
  | stateError _ _ waiting => exact facts_finish h waiting _ _
  | valueError _ _ waiting => exact facts_finish h waiting _ _
  | success _ _ _ _ waiting => exact facts_finish h waiting _ _
  | failure _ _ _ waiting => exact facts_finish h waiting _ _
  | memoryParity _ _ waiting => exact facts_finish h waiting _ _
  | programming _ _ _ waiting => exact facts_finish h waiting _ _
  | staleSuccess => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | staleFailure => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | staleParity => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | staleProgramming => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | staleError => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | queueResponse _ _ member _ _ notQueued => exact facts_queueResponse h member notQueued _
  | application => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | unmatched => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | closedResponse => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | responseProtocol _ _ p => exact facts_fail h p _
  | response _ _ unit p r _ member => exact facts_accept h member unit r
  | badResponse _ _ _ p => exact facts_fail h p _
  | codecResponseError _ _ _ p => exact facts_fail h p _
  | drainTcp => exact facts_drain h
  | drainBackend => exact facts_frame h rfl rfl rfl rfl rfl rfl
  | drainConfirmation => exact facts_frame h rfl rfl rfl rfl rfl rfl

theorem inv_step {s t : State} {i : Input} {o : Observation} (ht : Transition c s i o t)
    (h : Inv c s) : Inv c t := (step_facts ht h).1

/-- Every state reached from `initial` satisfies `Inv`. -/
theorem inv_reach {data : DataModel} {s : State}
    (h : Relation.ReflTransGen (fun s t : State => ∃ i o, Transition c s i o t) (initial data) s) :
    Inv c s := by
  induction h with
  | refl => exact inv_initial c data
  | tail _ step ih => obtain ⟨_, _, hs⟩ := step; exact inv_step hs ih

/-- The output queue never holds more than `tcpLimit` ADUs [TCP 4.1, 4.3.2]. -/
theorem tcp_le_limit {s : State} (h : Inv c s) : s.tcp.length ≤ c.tcpLimit :=
  (tcp_le_held h).trans h.places

#print axioms step_facts
#print axioms inv_reach

end Spec.Reach
