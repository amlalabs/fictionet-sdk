import DnsEngineRust.Record

/-! # Tick, part 4: a send

`touch_spec`: `Dns::touch` marks every connection with the route's key
active now, as the spec's `touch` says (RFC 7766 section 6.2.3). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

variable {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- A connection with key `key` becomes active at `now`. -/
def touchConn (key now : U64) (c : Connection) : Connection :=
  if c.key = key then { c with activity := now } else c

/-- The fields of an engine, as `touch`'s loop hands them back. -/
def fieldsOf (st : Dns L S A C Q P X) (cs : Array Connection C) :=
  (st.now, st.connection_count, st.opening_count, st.client_credits, st.draw, st.server_idle,
    st.output, st.config, st.lookups, st.rtts, cs, st.opening)

theorem touch_loop_spec (key : U64) :
    ∀ (n : Nat) (st : Dns L S A C Q P X) (k : Usize),
      st.connection_count.val ≤ C.val → st.connection_count.val - k.val = n →
      k.val ≤ st.connection_count.val →
      ∃ cs : Array Connection C, tick.Dns.touch_loop st key k = ok (fieldsOf st cs) ∧
        cs.val.take st.connection_count.val =
          st.connections.val.take k.val ++
            ((st.connections.val.take st.connection_count.val).drop k.val).map
              (touchConn key st.now) := by
  intro n
  induction n with
  | zero =>
    intro st k hc hn hle
    have he : k.val = st.connection_count.val := by omega
    have hnot : ¬ k < st.connection_count := by scalar_tac
    refine ⟨st.connections, ?_, ?_⟩
    · rw [tick.Dns.touch_loop]; simp [hnot, fieldsOf]
    · rw [he, List.drop_eq_nil_of_le (by simp)]; simp
  | succ n ih =>
    intro st k hc hn hle
    have hlt : k < st.connection_count := by scalar_tac
    have hkC : k.val < C.val := by omega
    have hkC' : k < C := by scalar_tac
    obtain ⟨k1, hadd, hk1⟩ := add_one_ok k (by scalar_tac)
    have hlen : st.connections.val.length = C.val := array_length _
    have hk : k.val < (st.connections.val.take st.connection_count.val).length := by
      simp [hlen]; omega
    have hdrop : (st.connections.val.take st.connection_count.val).drop k.val =
        st.connections.val[k.val]'(by omega) ::
          (st.connections.val.take st.connection_count.val).drop k1.val := by
      rw [List.drop_eq_getElem_cons hk, hk1]; simp
    by_cases hkey : (st.connections.val[k.val]'(by omega)).key = key
    · let c0 := st.connections.val[k.val]'(by omega)
      let st1 : Dns L S A C Q P X :=
        { st with connections := st.connections.set k { c0 with activity := st.now } }
      obtain ⟨cs, run, hcs⟩ := ih st1 k1 hc (by simp [st1]; omega) (by simp [st1]; omega)
      refine ⟨cs, ?_, ?_⟩
      · rw [tick.Dns.touch_loop]
        simp only [hlt, hkC', ↓reduceIte, index_ok _ _ hkC, bind_ok, hkey,
          Array.index_mut_usize, hadd]
        simpa [st1, fieldsOf, update_ok _ _ _ hkC, Array.update] using run
      · rw [hcs, hdrop]
        have h1 : (st.connections.val.set k.val { c0 with activity := st.now }).take (k.val + 1) =
            st.connections.val.take k.val ++ [{ c0 with activity := st.now }] :=
          take_set_succ _ _ _ (by omega)
        have h2 : ((st.connections.val.set k.val { c0 with activity := st.now }).take
            st.connection_count.val).drop (k.val + 1) =
            (st.connections.val.take st.connection_count.val).drop (k.val + 1) := by
          rw [List.take_set, List.drop_set_of_lt (by omega)]
        simp only [st1, Array.set_val_eq, hk1, h1, h2]
        simp [touchConn, hkey, c0]
    · obtain ⟨cs, run, hcs⟩ := ih st k1 hc (by omega) (by omega)
      refine ⟨cs, ?_, ?_⟩
      · rw [tick.Dns.touch_loop]
        simp only [hlt, hkC', ↓reduceIte, index_ok _ _ hkC, bind_ok, hkey, hadd]
        exact run
      · rw [hcs, hdrop, hk1, List.take_succ_eq_append_getElem (by omega)]
        simp only [List.map_cons, touchConn, hkey, ↓reduceIte, List.append_assoc,
          List.singleton_append]

theorem connView_touch (key now : U64) (c : Connection) :
    connView (touchConn key now c) =
      if (connView c).key = key.val then { connView c with activity := now.val } else connView c := by
  unfold touchConn
  by_cases e : c.key = key
  · simp [e, connView]
  · have : c.key.val ≠ key.val := fun v => e (UScalar.eq_of_val_eq v)
    simp [e, connView, this]

/-- `Dns::touch`: a message on a TCP route is activity on its connection
now (`touch`); a UDP route changes nothing. Only the connections change. -/
theorem touch_spec {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (r : Route) :
    ∃ cs, tick.Dns.touch st r = ok { st with connections := cs } ∧
      Rel cfg { st with connections := cs } (DnsEngine.touch s (routeView r)) := by
  cases r with
  | Udp l rm => exact ⟨st.connections, rfl, h⟩
  | Tcp key =>
    obtain ⟨cs, run, hcs⟩ := touch_loop_spec key _ st 0#usize h.connectionCount rfl (by simp)
    refine ⟨cs, by simp [tick.Dns.touch, run, fieldsOf], { h with connections := ?_ }⟩
    show s.connections.map _ = (cs.val.take st.connection_count.val).map connView
    have h0 : (0#usize).val = 0 := rfl
    rw [hcs, h.connections]
    simp only [h0, List.take_zero, List.nil_append, List.drop_zero, List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp, connView_touch, routeView, h.now]

/-! ## One lookup row rewritten -/

/-- Writing the row of the live slot at position `at` rewrites that
position of the live rows. -/
theorem live_set_at {T : Type} {N : Usize} {sl : slots.Slots T N} (h : SlotsOk sl)
    (at' : Nat) (hat : at' < sl.count.val) (slot : Usize)
    (hslot : slot.val = (sl.order.val[at']'(by rw [array_length]; have := h.count; omega)).val)
    (x : T) : live { sl with rows := sl.rows.set slot x } = (live sl).set at' x := by
  have h' : SlotsOk { sl with rows := sl.rows.set slot x } := ⟨h.count, h.nodup, h.bound⟩
  have hlen : (liveSlots sl).length = sl.count.val := h.liveSlots_length
  apply List.ext_getElem?
  intro k
  rw [live_getElem? h' k, List.getElem?_set, live_getElem? h k]
  rw [show liveSlots { sl with rows := sl.rows.set slot x } = liveSlots sl from rfl]
  simp only [Array.set_val_eq]
  have hat' : at' < (liveSlots sl).length := by omega
  have hget : (liveSlots sl)[at'] = sl.order.val[at']'(by rw [array_length]; have := h.count; omega) := by
    simp [liveSlots]
  by_cases hk : k < (liveSlots sl).length
  · rw [List.getElem?_eq_getElem hk, Option.bind_some, List.getElem?_set]
    have hin := h.mem_bound (List.getElem_mem hk)
    by_cases hka : at' = k
    · subst hka
      have : slot.val = ((liveSlots sl)[at']).val := by rw [hget]; exact hslot
      simp [this, array_length, hin, h.live_length, hat]
    · have hne : slot.val ≠ ((liveSlots sl)[k]).val := by
        intro he
        rw [hslot, ← hget] at he
        exact hka ((List.Nodup.getElem_inj_iff h.liveSlots_nodup).mp (UScalar.eq_of_val_eq he))
      simp [hne, hka]
  · have hnone : (liveSlots sl)[k]? = none := List.getElem?_eq_none (by omega)
    have hka : at' ≠ k := by omega
    simp [hnone, hka]

theorem credits_set (l : List DnsEngine.Pending) (k : Nat) (hk : k < l.length)
    (x : DnsEngine.Pending) :
    DnsEngine.clientCredits (l.set k x) + DnsEngine.pendingCredits l[k] =
      DnsEngine.clientCredits l + DnsEngine.pendingCredits x := by
  unfold DnsEngine.clientCredits
  induction l generalizing k with
  | nil => simp at hk
  | cons y ys ih =>
    cases k with
    | zero => simp only [List.set_cons_zero, Admission.charge_cons, List.getElem_cons_zero]; omega
    | succ k =>
      have := ih k (by simpa using hk)
      simp only [List.set_cons_succ, Admission.charge_cons, List.getElem_cons_succ]
      omega

theorem pending_le_credits (l : List DnsEngine.Pending) (q : DnsEngine.Pending) (hq : q ∈ l) :
    DnsEngine.pendingCredits q ≤ DnsEngine.clientCredits l := by
  unfold DnsEngine.clientCredits
  induction l with
  | nil => simp at hq
  | cons y ys ih =>
    simp only [Admission.charge_cons]
    rcases List.mem_cons.mp hq with rfl | hq
    · omega
    · have := ih hq; omega

/-- Appending a fresh transmission to one row keeps the keys distinct. -/
theorem attemptKeys_set_perm (l : List DnsEngine.Pending) (k : Nat) (hk : k < l.length)
    (x : DnsEngine.Pending) (a : DnsEngine.Attempt) (hx : x.attempts = l[k].attempts ++ [a]) :
    (attemptKeys (l.set k x)).Perm (attemptKeys l ++ [attemptKey a]) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons y ys ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hx
      simp only [List.set_cons_zero, attemptKeys, List.flatMap_cons, hx, List.map_append,
        List.map_singleton, List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm)
    | succ k =>
      simp only [List.getElem_cons_succ] at hx
      have := ih k (by simpa using hk) hx
      simp only [List.set_cons_succ, attemptKeys, List.flatMap_cons, List.append_assoc] at this ⊢
      exact List.Perm.append_left _ this

/-- `sentState`'s map over the lookups rewrites the sending lookup's
position only: handles are distinct. -/
theorem map_handle_set (l : List DnsEngine.Pending) (k : Nat) (hk : k < l.length)
    (hn : (l.map (·.request.handle)).Nodup) (x : DnsEngine.Pending) :
    l.map (fun y => if y.request.handle = l[k].request.handle then x else y) = l.set k x := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_set]
  by_cases hi : k = i
  · subst hi; simp
  · have hil : i < l.length := by simpa using h2
    have : l[i].request.handle ≠ l[k].request.handle := by
      intro he
      have := (List.Nodup.getElem_inj_iff hn (i := i) (j := k) (hi := by simpa using hil)
        (hj := by simpa using hk)).mp (by simpa using he)
      exact hi this.symm
    simp [hi, this]

end DnsEngineRust
