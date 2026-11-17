import ModbusEngineSpec.Capacity

/-! # Memory bound

Every list the engine state holds stays within limits, in every state
reached from `initial` by any inputs. They are spec-only facts: no
translation is imported.

| State | Bound | Theorem |
| --- | --- | --- |
| `connections` | `transport.connectionLimit` | `Capacity.connections_bounded` |
| `pending` | `clientLimit` (at most 16) | `Reach.Inv.clients` |
| `slots` | `serverLimit` (at most 16) | `servers_bounded` |
| `tcp` | `tcpLimit` | `Capacity.tcp_bounded` |
| `backend` | `serverLimit` | `backend_bounded` |
| `streams` | `tcpLimit` | `streams_bounded` |
| objects of one stream | 256, the one-byte Object Id [APP 6.21] | `objects_bounded` |
| `confirmations` | `owed`, which only an application demand or a stream continuation raises | `owed_step`, `confirmations_le_owed` |

`memory_bounded` states the first seven together. The confirmation queue
has no configured limit: the application that makes the demands reads it.
`owed_step` shows that no input from a peer, from TCP management, from the
backend or from the clock adds to what the engine owes the application.
-/

namespace Spec.Bounds

open Spec Spec.Reach Spec.Capacity

variable {c : Config} {s t : State}

/-! ## What time and responses leave alone -/

/-- A part of the state that a failed transaction and a change of the
pending list leave alone is left alone by expiring timers. -/
theorem fold_proj {α : Type} (f : State → α)
    (fail : ∀ s p why, f (failPending s p why) = f s)
    (upd : ∀ (s : State) (ps : List Pending), f { s with pending := ps } = f s)
    (now : Nat) : ∀ (ps : List Pending) (base : State),
      f (ps.foldl (expireOne now) base) = f base := by
  intro ps
  induction ps with
  | nil => intro base; rfl
  | cons p ps ih =>
    intro base
    rw [List.foldl_cons, ih]
    unfold expireOne
    split
    · split
      · split
        · exact fail _ _ _
        · exact upd _ _
      · rfl
    · rfl

theorem slots_tick (s : State) (d : Nat) : (tick s d).slots = s.slots :=
  fold_proj (·.slots) (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ _

theorem backend_tick (s : State) (d : Nat) : (tick s d).backend = s.backend :=
  fold_proj (·.backend) (fun _ _ _ => rfl) (fun _ _ => rfl) _ _ _

theorem slots_accept (s : State) (p : Pending) (unit : Byte) (r : Response) :
    (acceptResponse s p unit r).slots = s.slots := by
  unfold acceptResponse
  dsimp only
  repeat' first | rfl | (split <;> try dsimp only)

theorem backend_accept (s : State) (p : Pending) (unit : Byte) (r : Response) :
    (acceptResponse s p unit r).backend = s.backend := by
  unfold acceptResponse
  dsimp only
  repeat' first | rfl | (split <;> try dsimp only)

theorem tcp_accept (s : State) (p : Pending) (unit : Byte) (r : Response) :
    (acceptResponse s p unit r).tcp = s.tcp.filter (fun x => !x.forRequest p.key) := by
  unfold acceptResponse
  dsimp only
  repeat' first | rfl | (split <;> try dsimp only)

theorem pending_accept (s : State) (p : Pending) (unit : Byte) (r : Response) :
    (acceptResponse s p unit r).pending = s.pending.filter (fun x => x.key != p.key) := by
  unfold acceptResponse
  dsimp only
  repeat' first | rfl | (split <;> try dsimp only)

/-- The output queue after time passes keeps a subsequence of its ADUs. -/
theorem tcp_tick (s : State) (d : Nat) : (tick s d).tcp.Sublist s.tcp := by
  unfold tick
  have fold : ∀ (ps : List Pending) (base : State),
      (ps.foldl (expireOne (s.now + d)) base).tcp.Sublist base.tcp := by
    intro ps
    induction ps with
    | nil => intro base; exact List.Sublist.refl _
    | cons p ps ih =>
      intro base
      rw [List.foldl_cons]
      refine (ih _).trans ?_
      unfold expireOne
      split
      · split
        · split
          · exact List.filter_sublist
          · exact List.Sublist.refl _
        · exact List.Sublist.refl _
      · exact List.Sublist.refl _
  exact fold _ _

/-- A drain keeps the server transactions, less the one whose reply left. -/
theorem slots_drain (s : State) : (drainTcp s).2.slots.Sublist s.slots := by
  cases hq : s.tcp with
  | nil => simp [drainTcp, hq]
  | cons out rest =>
    cases out with
    | request key attempt cn r adu => simp [drainTcp, hq]
    | response slot cn adu =>
      cases slot with
      | none => simp [drainTcp, hq]
      | some key => simp [drainTcp, hq]

theorem backend_drain (s : State) : (drainTcp s).2.backend = s.backend := by
  cases hq : s.tcp with
  | nil => simp [drainTcp, hq]
  | cons out rest =>
    cases out with
    | request key attempt cn r adu => simp [drainTcp, hq]
    | response slot cn adu =>
      cases slot with
      | none => simp [drainTcp, hq]
      | some key => simp [drainTcp, hq]

/-! ## Server transactions [TCP 4.4.2.1] -/

/-- A step keeps the server transactions within `serverLimit`: a request is
allocated one only while fewer are in use. -/
theorem servers_step {i : Input} {o : Observation} (ht : Transition c s i o t)
    (h : s.slots.length ≤ c.serverLimit) : t.slots.length ≤ c.serverLimit := by
  cases ht
  all_goals first
    | exact h
    | exact (List.length_filter_le _ _).trans h
    | (rw [slots_tick]; exact h)
    | (rw [slots_accept]; exact h)
    | exact (slots_drain _).length_le.trans h
    | (simp only [refuse, finish, List.length_append, List.length_map,
        List.length_cons, List.length_nil]
       omega)

/-- At most `serverLimit` server transactions are in use, in every
reachable state [TCP 4.4.2.1]. -/
theorem servers_bounded {data : DataModel} (h : Steps c (initial data) s) :
    s.slots.length ≤ c.serverLimit := by
  induction h with
  | refl => exact Nat.zero_le _
  | tail _ step ih => obtain ⟨_, _, hs⟩ := step; exact servers_step hs ih

#print axioms servers_bounded

/-! ## Backend invocations [TCP 4.4.2.3-4] -/

/-- What ties the backend queue to the server transactions. Each queued
invocation belongs to its own executing transaction, and a reply is in
the output queue only for a transaction that has finished. -/
structure Served (s : State) : Prop where
  keys : (s.backend.map Invocation.key).Nodup
  holder : ∀ i ∈ s.backend, ∃ x ∈ s.slots, x.key = i.key ∧ x.connection = i.connection ∧
    ∃ q, x.phase = .executing q
  ready : ∀ k conn adu, TcpOutput.response (some k) conn adu ∈ s.tcp →
    ∀ x ∈ s.slots, x.key = k → ∃ r, x.phase = .ready r

theorem served_initial (data : DataModel) : Served (initial data) :=
  ⟨by simp [initial], by simp [initial], by simp [initial]⟩

/-- A step that leaves the backend queue and the server transactions
alone, and queues no new slot reply. -/
theorem Served.frame (h : Served s) (hb : t.backend = s.backend) (hs : t.slots = s.slots)
    (ht : ∀ k conn adu, TcpOutput.response (some k) conn adu ∈ t.tcp →
      TcpOutput.response (some k) conn adu ∈ s.tcp) : Served t :=
  ⟨hb ▸ h.keys, fun i hi => by rw [hs]; exact h.holder i (hb ▸ hi),
    fun k conn adu hm x hx => h.ready k conn adu (ht k conn adu hm) x (hs ▸ hx)⟩

theorem served_close (h : Served s) (conn : Nat) : Served (close s conn) := by
  refine ⟨nodup_map_sublist _ List.filter_sublist h.keys, ?_, ?_⟩
  · intro i hi
    have hi' := List.mem_filter.mp hi
    obtain ⟨x, hx, hk, hc, hq⟩ := h.holder i hi'.1
    refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hk, hc, hq⟩
    rw [hc]; exact hi'.2
  · intro k cn adu hm x hx
    exact h.ready k cn adu (List.mem_filter.mp hm).1 x (List.mem_filter.mp hx).1

/-- A refused request takes a transaction that is ready at once. -/
theorem served_refuse (h : Served s) (conn : Nat) (tid : Fin 65536) (unit : Byte) (fc : Nat)
    (code : Byte) : Served (refuse s conn tid unit fc code) := by
  refine ⟨h.keys, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, hx, hk⟩ := h.holder i hi
    exact ⟨x, List.mem_append_left _ hx, hk⟩
  · intro k cn adu hm x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.ready k cn adu hm x hx
    · rw [List.mem_singleton.mp hx]; exact fun _ => ⟨_, rfl⟩

/-- An accepted request takes a fresh transaction and one invocation. -/
theorem served_accept (inv : Inv c s) (h : Served s) (conn : Nat) (tid : Fin 65536)
    (unit : Byte) (q : Request) :
    Served { s with
      nextKey := s.nextKey + 1
      slots := s.slots ++ [⟨s.nextKey, conn, tid, unit, .executing q⟩]
      backend := s.backend ++ [⟨s.nextKey, conn, q⟩] } := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.keys, by simp, ?_⟩
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨x, hx, hk, -⟩ := h.holder i hi
    have := inv.slotFresh x hx
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    omega
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨x, hx, hk⟩ := h.holder i hi
      exact ⟨x, List.mem_append_left _ hx, hk⟩
    · rw [List.mem_singleton.mp hi]
      exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl, _, rfl⟩
  · intro k cn adu hm x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.ready k cn adu hm x hx
    · intro hk
      obtain ⟨y, hy, hyk, -⟩ := inv.rspHolder k cn adu hm
      have := inv.slotFresh y hy
      rw [List.mem_singleton.mp hx] at hk
      dsimp only at hk
      omega

/-- A finished service leaves the backend queue and becomes ready. -/
theorem served_finish (h : Served s) (slot : Slot) (m : DataModel) (r : Response) :
    Served (finish s slot m r) := by
  refine ⟨nodup_map_sublist _ List.filter_sublist h.keys, ?_, ?_⟩
  · intro i hi
    have hi' := List.mem_filter.mp hi
    obtain ⟨x, hx, hk, hc, hq⟩ := h.holder i hi'.1
    have ne : x.key ≠ slot.key := by
      rw [hk]; simpa using hi'.2
    exact ⟨x, List.mem_map.mpr ⟨x, hx, by simp [ne]⟩, hk, hc, hq⟩
  · intro k cn adu hm x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    by_cases e : y.key = slot.key
    · intro _; simp [e]
    · simp only [e, ite_false]
      exact h.ready k cn adu hm y hy

/-- A reply is queued only for a transaction that is ready. -/
theorem served_queue (inv : Inv c s) (h : Served s) {slot : Slot} (member : slot ∈ s.slots)
    {r : Response} (ready : slot.phase = .ready r) :
    Served { s with tcp := s.tcp ++
      [responseOutput (some slot.key) slot.connection slot.tid slot.unit r] } := by
  refine ⟨h.keys, h.holder, ?_⟩
  intro k cn adu hm x hx hk
  rcases List.mem_append.mp hm with hm | hm
  · exact h.ready k cn adu hm x hx hk
  · simp only [responseOutput, List.mem_singleton, TcpOutput.response.injEq, Option.some.injEq]
      at hm
    have : x = slot := slot_unique inv hx member (by rw [hk]; exact hm.1)
    rw [this]; exact ⟨r, ready⟩

theorem served_drain (h : Served s) : Served (drainTcp s).2 := by
  cases hq : s.tcp with
  | nil =>
    have : (drainTcp s).2 = s := by simp [drainTcp, hq]
    rw [this]; exact h
  | cons out rest =>
    have sub : ∀ x ∈ rest, x ∈ s.tcp := fun x hx => by rw [hq]; exact List.mem_cons_of_mem _ hx
    cases out with
    | request key attempt cn r adu =>
      exact h.frame (by simp [drainTcp, hq]) (by simp [drainTcp, hq])
        (fun k conn adu hm => sub _ (by simpa [drainTcp, hq] using hm))
    | response slot cn adu =>
      cases slot with
      | none =>
        exact h.frame (by simp [drainTcp, hq]) (by simp [drainTcp, hq])
          (fun k conn adu hm => sub _ (by simpa [drainTcp, hq] using hm))
      | some key =>
        have hb : (drainTcp s).2.backend = s.backend := by simp [drainTcp, hq]
        have hs : (drainTcp s).2.slots = s.slots.filter (fun x => x.key != key) := by
          simp [drainTcp, hq]
        have ht : (drainTcp s).2.tcp = rest := by simp [drainTcp, hq]
        have head : TcpOutput.response (some key) cn adu ∈ s.tcp := by
          rw [hq]; exact List.mem_cons_self
        refine ⟨hb ▸ h.keys, ?_, ?_⟩
        · intro i hi
          rw [hb] at hi
          obtain ⟨x, hx, hk, hc, q, hq'⟩ := h.holder i hi
          refine ⟨x, ?_, hk, hc, q, hq'⟩
          rw [hs]
          refine List.mem_filter.mpr ⟨hx, ?_⟩
          have ne : x.key ≠ key := by
            intro e
            obtain ⟨r, hr⟩ := h.ready key cn adu head x hx e
            rw [hq'] at hr; cases hr
          simpa using ne
        · intro k conn adu' hm x hx
          rw [ht] at hm
          rw [hs] at hx
          exact h.ready k conn adu' (sub _ hm) x (List.mem_filter.mp hx).1

/-- Every step keeps the backend queue tied to the server transactions. -/
theorem served_step {i : Input} {o : Observation} (ht : Transition c s i o t)
    (inv : Inv c s) (h : Served s) : Served t := by
  cases ht
  case close => exact served_close h _
  case unusableClose => exact served_close h _
  case serialOnly => exact served_refuse h _ _ _ _ _
  case unsupported => exact served_refuse h _ _ _ _ _
  case rejectedUnsupported => exact served_refuse h _ _ _ _ _
  case rejected => exact served_refuse h _ _ _ _ _
  case accept => exact served_accept inv h _ _ _ _
  case addressError => exact served_finish h _ _ _
  case stateError => exact served_finish h _ _ _
  case valueError => exact served_finish h _ _ _
  case success => exact served_finish h _ _ _
  case failure => exact served_finish h _ _ _
  case memoryParity => exact served_finish h _ _ _
  case programming => exact served_finish h _ _ _
  case queueResponse member ready _ _ _ => exact served_queue inv h member ready
  case drainTcp => exact served_drain h
  case drainBackend =>
    exact ⟨nodup_map_sublist _ (List.tail_sublist _) h.keys,
      fun i hi => h.holder i (List.mem_of_mem_tail hi), h.ready⟩
  case tick =>
    exact h.frame (backend_tick _ _) (slots_tick _ _)
      (fun _ _ _ hm => (tcp_tick _ _).subset hm)
  case response =>
    exact h.frame (backend_accept _ _ _ _) (slots_accept _ _ _ _)
      (fun _ _ _ hm => by rw [tcp_accept] at hm; exact (List.mem_filter.mp hm).1)
  all_goals first
    | exact h.frame rfl rfl (fun _ _ _ hm => hm)
    | exact h.frame rfl rfl (fun _ _ _ hm => (List.mem_filter.mp hm).1)
    | exact h.frame rfl rfl (fun _ _ _ hm => by
        simpa [submit, retryPending, requestOutput, responseOutput] using hm)

theorem served_reach {data : DataModel} (h : Steps c (initial data) s) : Served s := by
  induction h with
  | refl => exact served_initial data
  | tail hprev step ih => obtain ⟨_, _, hs⟩ := step; exact served_step hs (inv_reach hprev) ih

/-- The backend queue holds at most one invocation for each server
transaction, so at most `serverLimit` [TCP 4.4.2.1, 4.4.2.3]. -/
theorem backend_bounded {data : DataModel} (h : Steps c (initial data) s) :
    s.backend.length ≤ c.serverLimit := by
  have sv := served_reach h
  have := length_le_of_subset _ (s.slots.map Slot.key) sv.keys (fun k hk => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    obtain ⟨x, hx, hxk, -⟩ := sv.holder i hi
    exact hxk ▸ List.mem_map_of_mem hx)
  simp only [List.length_map] at this
  exact this.trans (servers_bounded h)

#print axioms backend_bounded

/-! ## Identification streams [APP 6.21] -/

/-- What bounds the stream operations. A stream with a page outstanding
has its transaction on its own connection, and the objects a stream
holds are distinct, with one-byte identifiers. -/
structure Streamed (s : State) : Prop where
  holder : ∀ st ∈ s.streams, st.pending = true →
    ∃ p ∈ s.pending, p.stream = some st.key ∧ p.connection = st.connection
  objects : ∀ st ∈ s.streams, (st.objects.map Prod.fst).Nodup ∧
    ∀ o ∈ st.objects, o.1 < 256 ∧ o.2.length ≤ 244

theorem streamed_initial (data : DataModel) : Streamed (initial data) :=
  ⟨by simp [initial], by simp [initial]⟩

/-- A step that keeps the streams, and keeps each transaction's stream
and connection. -/
theorem Streamed.remap (h : Streamed s) (hs : t.streams = s.streams)
    (hp : ∀ x ∈ s.pending, ∃ y ∈ t.pending, y.stream = x.stream ∧ y.connection = x.connection) :
    Streamed t := by
  refine ⟨?_, hs ▸ h.objects⟩
  intro st hst pend
  rw [hs] at hst
  obtain ⟨x, hx, hxs, hxc⟩ := h.holder st hst pend
  obtain ⟨y, hy, hys, hyc⟩ := hp x hx
  exact ⟨y, hy, hys.trans hxs, hyc.trans hxc⟩

theorem Streamed.frame (h : Streamed s) (hs : t.streams = s.streams)
    (hp : t.pending = s.pending) : Streamed t :=
  h.remap hs (fun x hx => ⟨x, hp ▸ hx, rfl, rfl⟩)

/-- Changing only the named transaction, and neither its stream nor its
connection. -/
theorem Streamed.update (h : Streamed s) (hs : t.streams = s.streams) (key : Nat)
    (g : Pending → Pending) (hg : ∀ x, (g x).stream = x.stream ∧ (g x).connection = x.connection)
    (hp : t.pending = s.pending.map (fun x => if x.key = key then g x else x)) : Streamed t := by
  refine h.remap hs (fun x hx => ?_)
  refine ⟨_, hp ▸ List.mem_map_of_mem hx, ?_⟩
  split
  · exact hg x
  · exact ⟨rfl, rfl⟩

theorem streamed_close (h : Streamed s) (conn : Nat) : Streamed (close s conn) := by
  refine ⟨?_, fun st hst => h.objects st (List.mem_filter.mp hst).1⟩
  intro st hst pend
  have hst' := List.mem_filter.mp hst
  obtain ⟨x, hx, hxs, hxc⟩ := h.holder st hst'.1 pend
  refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hxs, hxc⟩
  rw [hxc]; exact hst'.2

/-- Ending a transaction ends its stream. The transaction is named by its
key; the pending transaction with that key has the same stream. -/
theorem streamed_fail (h : Streamed s) (p : Pending) (why : Failure)
    (agree : ∀ x ∈ s.pending, x.key = p.key → x.stream = p.stream) :
    Streamed (failPending s p why) := by
  refine ⟨?_, fun st hst => h.objects st (List.mem_filter.mp hst).1⟩
  intro st hst pend
  have hst' := List.mem_filter.mp hst
  obtain ⟨x, hx, hxs, hxc⟩ := h.holder st hst'.1 pend
  refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hxs, hxc⟩
  have ne : x.key ≠ p.key := by
    intro e
    have := agree x hx e
    rw [hxs] at this
    simp [this] at hst'
  simpa using ne

theorem agree_of_mem (inv : Inv c s) {p : Pending} (hp : p ∈ s.pending) :
    ∀ x ∈ s.pending, x.key = p.key → x.stream = p.stream :=
  fun x hx e => by rw [pending_unique inv hx hp e]

/-- Expiring timers keeps the streams bounded. -/
theorem streamed_tick (inv : Inv c s) (h : Streamed s) (d : Nat) : Streamed (tick s d) := by
  unfold tick
  have fold : ∀ (ps : List Pending) (base : State), Streamed base →
      (∀ q ∈ ps, ∀ x ∈ base.pending, x.key = q.key → x.stream = q.stream) →
      Streamed (ps.foldl (expireOne (s.now + d)) base) := by
    intro ps
    induction ps with
    | nil => intro base hb _; exact hb
    | cons p ps ih =>
      intro base hb agree
      rw [List.foldl_cons]
      have hp := agree p List.mem_cons_self
      have rest : ∀ q ∈ ps, ∀ x ∈ base.pending, x.key = q.key → x.stream = q.stream :=
        fun q hq => agree q (List.mem_cons_of_mem _ hq)
      apply ih
      · unfold expireOne
        split
        · split
          · split
            · exact streamed_fail hb p _ hp
            · exact hb.remap rfl (fun x hx =>
                ⟨_, List.mem_map_of_mem hx, by split <;> exact ⟨rfl, rfl⟩⟩)
          · exact hb
        · exact hb
      · intro q hq x hx e
        unfold expireOne at hx
        split at hx
        · split at hx
          · split at hx
            · exact rest q hq x (List.mem_filter.mp hx).1 e
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              by_cases c1 : y.key = p.key
              · simp only [c1, ite_true] at e ⊢
                exact rest q hq y hy (c1.trans e)
              · simp only [c1, ite_false] at e ⊢
                exact rest q hq y hy e
          · exact rest q hq x hx e
        · exact rest q hq x hx e
  exact fold _ _ (h.frame rfl rfl) (fun q hq x hx e => agree_of_mem inv hq x hx e)

/-- A confirmed response retires its transaction. A page that has more to
follow leaves its stream idle with the objects `PageOk` allows; any other
response to a stream transaction ends the stream. -/
theorem streamed_accept (inv : Inv c s) (h : Streamed s) {p : Pending} (hp : p ∈ s.pending)
    (unit : Byte) {r : Response} (page : StreamOk s p r) :
    Streamed (acceptResponse s p unit r) := by
  have other : ∀ st ∈ s.streams, p.stream ≠ some st.key → st.pending = true →
      ∃ x ∈ s.pending.filter (fun x => x.key != p.key),
        x.stream = some st.key ∧ x.connection = st.connection := by
    intro st hst ne pend
    obtain ⟨x, hx, hxs, hxc⟩ := h.holder st hst pend
    refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hxs, hxc⟩
    have : x.key ≠ p.key := fun e => ne (by rw [← pending_unique inv hx hp e]; exact hxs)
    simpa using this
  unfold acceptResponse
  dsimp only
  split
  · rename_i key dr hk
    split
    · rename_i hfind
      refine ⟨fun st hst pend => other st hst ?_ pend, h.objects⟩
      rw [hk]
      intro e
      have := List.find?_eq_none.mp hfind st hst
      simp only [Option.some.injEq] at e
      simp [e] at this
    · rename_i st0 hfind
      have ok := page key hk st0 hfind
      split
      · refine ⟨?_, ?_⟩
        · intro st hst pend
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hst
          by_cases e : y.key = key
          · simp [e] at pend
          · simp only [e, ite_false] at pend ⊢
            exact other y hy (by rw [hk]; simpa using fun h => e h.symm) pend
        · intro st hst
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hst
          by_cases e : y.key = key
          · simp only [e, ite_true]
            exact ⟨ok.1, fun o ho =>
              ⟨ok.2.1 o.1 (List.mem_map_of_mem ho), ok.2.2.1 o ho⟩⟩
          · simp only [e, ite_false]
            exact h.objects y hy
      · refine ⟨?_, fun st hst => h.objects st (List.mem_filter.mp hst).1⟩
        intro st hst pend
        have hst' := List.mem_filter.mp hst
        exact other st hst'.1 (by rw [hk]; simpa using fun h => (by simpa using hst'.2 : st.key ≠ key) h.symm) pend
  · rename_i key hk _
    refine ⟨?_, fun st hst => h.objects st (List.mem_filter.mp hst).1⟩
    intro st hst pend
    have hst' := List.mem_filter.mp hst
    exact other st hst'.1 (by rw [hk]; simpa using fun h => (by simpa using hst'.2 : st.key ≠ key) h.symm) pend
  · rename_i hk
    exact ⟨fun st hst pend => other st hst (by rw [hk]; simp) pend, h.objects⟩

theorem streamed_drain (h : Streamed s) : Streamed (drainTcp s).2 := by
  cases hq : s.tcp with
  | nil =>
    have : (drainTcp s).2 = s := by simp [drainTcp, hq]
    rw [this]; exact h
  | cons out rest =>
    cases out with
    | request key attempt cn r adu =>
      refine h.remap (by simp [drainTcp, hq]) (fun x hx => ?_)
      have hp : (drainTcp s).2.pending = s.pending.map (fun p =>
          if p.key = key ∧ p.attempt = attempt then { p with phase := .sending, everSent := true }
          else p) := by simp [drainTcp, hq]
      refine ⟨_, hp ▸ List.mem_map_of_mem hx, ?_⟩
      split <;> exact ⟨rfl, rfl⟩
    | response slot cn adu =>
      cases slot with
      | none => exact h.frame (by simp [drainTcp, hq]) (by simp [drainTcp, hq])
      | some key => exact h.frame (by simp [drainTcp, hq]) (by simp [drainTcp, hq])

/-- Every step keeps the streams bounded. -/
theorem streamed_step {i : Input} {o : Observation} (ht : Transition c s i o t)
    (inv : Inv c s) (h : Streamed s) : Streamed t := by
  cases ht with
  | close conn => exact streamed_close h conn
  | unusableClose conn => exact streamed_close h conn
  | submit =>
    exact h.remap rfl (fun x hx => ⟨x, List.mem_append_left _ hx, rfl, rfl⟩)
  | startStream d conn tid unit target code =>
    refine ⟨?_, ?_⟩
    · intro st hst pend
      rcases List.mem_append.mp hst with hst | hst
      · obtain ⟨x, hx, hxs⟩ := h.holder st hst pend
        exact ⟨x, List.mem_append_left _ hx, hxs⟩
      · rw [List.mem_singleton.mp hst]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl⟩
    · intro st hst
      rcases List.mem_append.mp hst with hst | hst
      · exact h.objects st hst
      · rw [List.mem_singleton.mp hst]; simp
  | continueStream st tid member idle =>
    refine ⟨?_, ?_⟩
    · intro x hx pend
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      by_cases e : y.key = st.key
      · have : y = st := stream_unique inv hy member e
        subst this
        refine ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_, ?_⟩ <;> simp
      · simp only [e, ite_false] at pend ⊢
        obtain ⟨x, hx, hxs⟩ := h.holder y hy pend
        exact ⟨x, List.mem_append_left _ hx, hxs⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      by_cases e : y.key = st.key
      · simp only [e, ite_true]; exact h.objects y hy
      · simp only [e, ite_false]; exact h.objects y hy
  | retry p tid member =>
    refine h.remap rfl (fun x hx => ?_)
    refine ⟨_, List.mem_map_of_mem hx, ?_⟩
    split
    · rename_i e
      rw [pending_unique inv hx member e]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  | sendOk p =>
    exact h.remap rfl (fun x hx => ⟨_, List.mem_map_of_mem hx, by split <;> exact ⟨rfl, rfl⟩⟩)
  | sendFailed p member => exact streamed_fail h p _ (agree_of_mem inv member)
  | tick delta => exact streamed_tick inv h delta
  | responseProtocol _ _ p _ member => exact streamed_fail h p _ (agree_of_mem inv member)
  | response _ _ unit p r _ member _ good => exact streamed_accept inv h member unit good.2.2
  | badResponse _ _ _ p _ _ member => exact streamed_fail h p _ (agree_of_mem inv member)
  | codecResponseError _ _ _ p _ _ member => exact streamed_fail h p _ (agree_of_mem inv member)
  | drainTcp => exact streamed_drain h
  | _ => exact h.frame rfl rfl

theorem streamed_reach {data : DataModel} (h : Steps c (initial data) s) : Streamed s := by
  induction h with
  | refl => exact streamed_initial data
  | tail hprev step ih => obtain ⟨_, _, hs⟩ := step; exact streamed_step hs (inv_reach hprev) ih

theorem length_pending_split (l : List StreamSession) :
    l.length = (l.filter (fun st => st.pending)).length +
      (l.filter (fun st => !st.pending)).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : a.pending <;> simp [h, ih] <;> omega

/-- Stream operations fit in the places admitted work holds: an idle
stream holds one, and a stream with a page outstanding has a transaction
that holds one [APP 6.21; TCP 4.4.1.2]. -/
theorem streams_bounded {data : DataModel} (h : Steps c (initial data) s) :
    s.streams.length ≤ c.tcpLimit := by
  have inv := inv_reach h
  have sd := streamed_reach h
  have busy := length_le_of_subset
    ((s.streams.filter (fun st => st.pending)).map StreamSession.key)
    (s.pending.filterMap Pending.stream)
    (nodup_map_sublist _ List.filter_sublist inv.streamKeys) (fun k hk => by
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hk
      have hst' := List.mem_filter.mp hst
      obtain ⟨p, hp, hps, -⟩ := sd.holder st hst'.1 hst'.2
      exact List.mem_filterMap.mpr ⟨p, hp, hps⟩)
  have le := List.length_filterMap_le Pending.stream s.pending
  have split := length_pending_split s.streams
  have places := inv.places
  unfold held at places
  simp only [List.length_map] at busy
  omega

/-- A stream holds at most 256 objects: no object twice, and the Object Id
is one byte [APP 6.21]. -/
theorem objects_bounded {data : DataModel} (h : Steps c (initial data) s) :
    ∀ st ∈ s.streams, st.objects.length ≤ 256 := by
  intro st hst
  obtain ⟨nodup, small⟩ := (streamed_reach h).objects st hst
  have := length_le_of_subset _ (List.range 256) nodup (fun i hi => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (small o ho).1)
  simpa using this

/-- The accumulated object data is bounded in bytes, including across an
arbitrarily long peer stream. This follows from the protocol's byte-sized
identifiers and indivisible objects, with no extra implementation cap. -/
theorem stream_payload_bounded {data : DataModel} (h : Steps c (initial data) s) :
    ∀ st ∈ s.streams, (st.objects.map (fun o => o.2.length)).sum ≤ 256 * 244 := by
  intro st hst
  have perObject := (streamed_reach h).objects st hst
  have sumBound : ∀ xs : List (Nat × Bytes),
      (∀ o ∈ xs, o.2.length ≤ 244) →
      (xs.map (fun o => o.2.length)).sum ≤ xs.length * 244 := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro hx
      have head := hx x List.mem_cons_self
      have tail := ih (fun o ho => hx o (List.mem_cons_of_mem _ ho))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  exact (sumBound st.objects (fun o ho => (perObject.2 o ho).2)).trans
    (Nat.mul_le_mul_right 244 (objects_bounded h st hst))

/-- Every list of the engine state but the confirmation queue is within a
limit of the configuration or of the protocol, in every state reached from
`initial` by any inputs [TCP 4.2.1.1, 4.3.2, 4.4.1.2, 4.4.2.1; APP 6.21]. -/
theorem memory_bounded {data : DataModel} (h : Steps c (initial data) s) :
    s.connections.length ≤ c.transport.connectionLimit ∧
    s.pending.length ≤ c.clientLimit ∧
    s.slots.length ≤ c.serverLimit ∧
    s.tcp.length ≤ c.tcpLimit ∧
    s.backend.length ≤ c.serverLimit ∧
    s.streams.length ≤ c.tcpLimit ∧
    ∀ st ∈ s.streams, st.objects.length ≤ 256 :=
  ⟨connections_bounded h, (inv_reach h).clients, servers_bounded h, tcp_bounded h,
    backend_bounded h, streams_bounded h, objects_bounded h⟩

#print axioms memory_bounded
#print axioms stream_payload_bounded

/-! ## Confirmations [TCP 4.4.1.1-3]

The confirmation queue is read by the application that makes the demands,
so it has no configured limit. What can be said for every input is who
adds to it. `owed` counts the confirmations queued and those still to
come: at most two for each pending transaction (a page, then the stream's
completion) and one for each stream operation. Only an application demand
or a stream continuation raises it. A peer's ADUs, a peer's close, TCP
management's send results, backend results and the clock never do. -/

/-- Confirmations queued, and those the outstanding work can still add. -/
def owed (s : State) : Nat :=
  s.confirmations.length + 2 * s.pending.length + s.streams.length

/-- What an input may add to `owed`: an application demand, or the
engine's own continuation of a stream. -/
def cost : Input → Nat
  | .submit .. => 2
  | .startStream .. => 3
  | .continueStream .. => 2
  | _ => 0

theorem confirmations_le_owed (s : State) : s.confirmations.length ≤ owed s := by
  unfold owed; omega

theorem length_part {α : Type} (f : α → Nat) (n : Nat) (l : List α) :
    (l.filter (fun x => f x == n)).length + (l.filter (fun x => f x != n)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : f a = n <;> simp [h] <;> omega

theorem length_filter_and {α : Type} (p q : α → Bool) (l : List α) :
    (l.filter (fun x => p x && q x)).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih => cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;> omega

/-- Ending a transaction that is pending adds its one confirmation. -/
theorem owed_fail (p : Pending) (why : Failure) (hp : ∃ x ∈ s.pending, x.key = p.key) :
    owed (failPending s p why) ≤ owed s := by
  obtain ⟨x, hx, hk⟩ := hp
  have lt : (s.pending.filter (fun x => x.key != p.key)).length < s.pending.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp [hk]⟩
  have le : (s.streams.filter (fun st => some st.key != p.stream)).length ≤ s.streams.length :=
    List.length_filter_le _ _
  simp only [owed, failPending, retire, List.length_append, List.length_cons, List.length_nil]
  omega

theorem owed_close (s : State) (conn : Nat) : owed (close s conn) ≤ owed s := by
  have hp := length_part Pending.connection conn s.pending
  have hs := length_part StreamSession.connection conn s.streams
  have hi := length_filter_and (fun st : StreamSession => st.connection == conn)
    (fun st => !st.pending) s.streams
  simp only [owed, close, List.length_append, List.length_map]
  omega

theorem owed_tick (inv : Inv c s) (d : Nat) : owed (tick s d) ≤ owed s := by
  unfold tick
  have fold : ∀ (ps : List Pending) (base : State), (ps.map Pending.key).Nodup →
      (∀ q ∈ ps, ∃ x ∈ base.pending, x.key = q.key) →
      owed (ps.foldl (expireOne (s.now + d)) base) ≤ owed base := by
    intro ps
    induction ps with
    | nil => intro base _ _; exact Nat.le_refl _
    | cons p ps ih =>
      intro base nodup have_
      rw [List.foldl_cons]
      rw [List.map_cons, List.nodup_cons] at nodup
      have hp := have_ p List.mem_cons_self
      have rest : ∀ q ∈ ps, ∃ x ∈ base.pending, x.key = q.key ∧ x.key ≠ p.key := by
        intro q hq
        obtain ⟨x, hx, hk⟩ := have_ q (List.mem_cons_of_mem _ hq)
        refine ⟨x, hx, hk, fun e => nodup.1 ?_⟩
        rw [← e, hk]; exact List.mem_map_of_mem hq
      refine (ih _ nodup.2 ?_).trans ?_
      · intro q hq
        obtain ⟨x, hx, hk, ne⟩ := rest q hq
        unfold expireOne
        split
        · split
          · split
            · exact ⟨x, List.mem_filter.mpr ⟨hx, by simpa using ne⟩, hk⟩
            · exact ⟨_, List.mem_map_of_mem hx, by split <;> exact hk⟩
          · exact ⟨x, hx, hk⟩
        · exact ⟨x, hx, hk⟩
      · unfold expireOne
        split
        · split
          · split
            · exact owed_fail p _ hp
            · simp [owed]
          · exact Nat.le_refl _
        · exact Nat.le_refl _
  exact fold _ _ inv.pendingKeys (fun q hq => ⟨q, hq, rfl⟩)

/-- A confirmed response adds its confirmation and retires its
transaction; the last page of a stream adds the stream's completion and
ends the stream. -/
theorem owed_accept {p : Pending} (hp : p ∈ s.pending) (unit : Byte) (r : Response) :
    owed (acceptResponse s p unit r) ≤ owed s := by
  have lt : (s.pending.filter (fun x => x.key != p.key)).length < s.pending.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨p, hp, by simp⟩
  unfold acceptResponse
  dsimp only
  split
  · split
    · simp only [owed, retire, List.length_append, List.length_cons, List.length_nil]
      omega
    · rename_i st0 hfind
      split
      · simp only [owed, retire, List.length_append, List.length_cons, List.length_nil,
          List.length_map]
        omega
      · rename_i key _ _ _ _
        have gone : (s.streams.filter (fun x => x.key != key)).length < s.streams.length :=
          List.length_filter_lt_length_iff_exists.mpr
            ⟨st0, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩
        simp only [owed, retire, List.length_append, List.length_cons, List.length_nil]
        omega
  · have le := List.length_filter_le (fun x : StreamSession => x.key != ‹Nat›) s.streams
    simp only [owed, retire, List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [owed, retire, List.length_append, List.length_cons, List.length_nil]
    omega

theorem owed_drain (s : State) : owed (drainTcp s).2 = owed s := by
  cases hq : s.tcp with
  | nil => simp [drainTcp, hq]
  | cons out rest =>
    cases out with
    | request key attempt cn r adu => simp [drainTcp, hq, owed]
    | response slot cn adu =>
      cases slot with
      | none => simp [drainTcp, hq, owed]
      | some key => simp [drainTcp, hq, owed]

/-- No input but an application demand or a stream continuation adds to
what the engine owes the application. Requests, responses and closes from
a peer, send results, backend results, time and drains leave `owed` where
it was or lower [TCP 4.4.1.1-3]. -/
theorem owed_step {i : Input} {o : Observation} (ht : Transition c s i o t) (inv : Inv c s) :
    owed t ≤ owed s + cost i := by
  cases ht with
  | close conn => exact owed_close s conn
  | unusableClose conn => exact owed_close s conn
  | sendFailed p member => exact owed_fail p _ ⟨p, member, rfl⟩
  | tick delta => exact owed_tick inv delta
  | responseProtocol _ _ p _ member => exact owed_fail p _ ⟨p, member, rfl⟩
  | response _ _ unit p r _ member => exact owed_accept member unit r
  | badResponse _ _ _ p _ _ member => exact owed_fail p _ ⟨p, member, rfl⟩
  | codecResponseError _ _ _ p _ _ member => exact owed_fail p _ ⟨p, member, rfl⟩
  | drainTcp => exact (owed_drain s).le
  | _ =>
    simp only [owed, cost, submit, retryPending, refuse, finish, List.length_append,
      List.length_cons, List.length_nil, List.length_map, List.length_tail]
    omega

/-- A run of inputs that are neither application demands nor stream
continuations: any ADUs and closes from peers, send results, backend
results, time and drains. -/
inductive Quiet (c : Config) : State → State → Prop where
  | refl (s : State) : Quiet c s s
  | step {s t u : State} {i : Input} {o : Observation} (first : Transition c s i o t)
      (free : cost i = 0) (rest : Quiet c t u) : Quiet c s u

/-- Over any such run the confirmation queue stays within what was owed
when the run began: a peer cannot make it grow past the confirmations the
application's own demands are due [TCP 4.4.1.1-3]. -/
theorem confirmations_quiet (inv : Inv c s) (h : Quiet c s t) :
    t.confirmations.length ≤ owed s := by
  refine (confirmations_le_owed t).trans ?_
  induction h with
  | refl => exact Nat.le_refl _
  | step first free _ ih =>
    have := owed_step first inv
    rw [free, Nat.add_zero] at this
    exact (ih (inv_step first inv)).trans this

#print axioms owed_step

end Spec.Bounds
