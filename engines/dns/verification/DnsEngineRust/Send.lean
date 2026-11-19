import DnsEngineRust.Record

/-! # Tick, part 4: a send

`touch_spec`: `Dns::touch` marks every connection with the route's key
active now, as the spec's `touch` says (RFC 7766 section 6.2.3). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- A connection with key `key` becomes active at `now`. -/
def touchConn (key now : U64) (c : Connection) : Connection :=
  if c.key = key then { c with activity := now } else c

/-- The fields of an engine, as `touch`'s loop hands them back. -/
def fieldsOf (st : Dns B L S A C Q P X) (cs : Array Connection C) :=
  (st.now, st.connection_count, st.opening_count, st.client_credits, st.draw, st.server_idle,
    st.output, st.asked, st.next_handle, st.config, st.lookups, st.rtts, cs, st.opening)

theorem touch_loop_spec (key : U64) :
    ∀ (n : Nat) (st : Dns B L S A C Q P X) (k : Usize),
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
      let st1 : Dns B L S A C Q P X :=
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
theorem touch_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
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

/-- `Dns::touch` on any engine: only the connections change, and they
change as the spec's `touch` changes a state that reads them. -/
theorem touch_any (st : Dns B L S A C Q P X) (hc : st.connection_count.val ≤ C.val) (r : Route) :
    ∃ cs, tick.Dns.touch st r = ok { st with connections := cs } ∧
      ∀ s : DnsEngine.State, s.now = st.now.val →
        s.connections = (st.connections.val.take st.connection_count.val).map connView →
        (DnsEngine.touch s (routeView r)).connections =
          (cs.val.take st.connection_count.val).map connView := by
  cases r with
  | Udp l rm => exact ⟨st.connections, rfl, fun s _ hs => hs⟩
  | Tcp key =>
    obtain ⟨cs, run, hcs⟩ := touch_loop_spec key _ st 0#usize hc rfl (by simp)
    refine ⟨cs, by simp [tick.Dns.touch, run, fieldsOf], ?_⟩
    intro s hn hs
    have h0 : (0#usize).val = 0 := rfl
    show s.connections.map _ = _
    rw [hcs, hs]
    simp only [h0, List.take_zero, List.nil_append, List.drop_zero, List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp, connView_touch, routeView, hn]

theorem touch_lookups (s : DnsEngine.State) (r : DnsEngine.Route) :
    (DnsEngine.touch s r).lookups = s.lookups := by cases r <;> rfl

theorem touch_now (s : DnsEngine.State) (r : DnsEngine.Route) :
    (DnsEngine.touch s r).now = s.now := by cases r <;> rfl

/-- `Rel` survives `touch` when the connections follow it. -/
theorem rel_touch {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) (r : Route)
    (cs : Array Connection C)
    (hcs : (DnsEngine.touch s (routeView r)).connections =
      (cs.val.take st.connection_count.val).map connView) :
    Rel cfg { st with connections := cs } (DnsEngine.touch s (routeView r)) := by
  cases r with
  | Udp l rm => exact { h with connections := hcs }
  | Tcp key => exact { h with connections := hcs }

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

/-! ## `send` -/

/-- `Dns::send` for the live lookup at position `at` (slot `slot`) to its
next server `j` on route `r` with ID `id`, fresh on that route: the
engine makes the spec's `sentState` with the transmission `udpAttempt`
(the route, the ID, the current question, `queryOpt`, sent now), and the
lookups change at that position only. -/
theorem send_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (j : Usize) (hj : j.val < serverCount p)
    (hnext : isNextAt cfg.retryLimit p (allInSpec cfg p) j.val = true)
    (hwork : 0 < p.remaining.val) (r : Route) (id : U16) (delay : U64)
    (hdelay : delay.val < 2 ^ 63)
    (hfresh : ∀ q ∈ s.lookups, ∀ old ∈ q.attempts, routeView r = old.route → fin16 id ≠ old.id) :
    ∃ st', tick.Dns.send st slot j r id delay (allInSpec cfg p) = ok st' ∧
      Rel cfg st' (DnsEngine.sentState cfg s (pendView p) (udpAttempt s p r id)
        (epView (serverRow p j.val)) delay.val) ∧
      (DnsEngine.sentState cfg s (pendView p) (udpAttempt s p r id)
        (epView (serverRow p j.val)) delay.val).lookups =
        s.lookups.set at'.val (sentRow cfg (pendView p) (udpAttempt s p r id)
          (epView (serverRow p j.val)) s.now delay.val) := by
  have hag := h.agrees
  have hlo := h.lookupsOk
  obtain ⟨hN, _⟩ := hlo.live_drop at'.val hat
  have hl : at'.val < (liveSlots st.lookups).length := by rw [hlo.liveSlots_length]; exact hat
  have hget : (liveSlots st.lookups)[at'.val] = st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := hlo.count; omega) := by simp [liveSlots]
  have hrowp : st.lookups.rows.val[slot.val]? = some p := by
    have := live_getElem? hlo at'.val
    rw [hp, List.getElem?_eq_getElem hl, Option.bind_some, hget, ← hslot] at this
    exact this.symm
  have hslotL : slot.val < L.val := by rw [hslot]; exact hN
  have hslotL' : slot < L := by scalar_tac
  have hpe : st.lookups.rows.val[slot.val]'(by rw [array_length]; exact hslotL) = p := by
    rw [List.getElem?_eq_getElem (by rw [array_length]; exact hslotL)] at hrowp
    exact Option.some.inj hrowp
  have hplive : p ∈ live st.lookups := List.mem_of_getElem? hp
  have hrow := h.rows p hplive
  have hlen : at'.val < s.lookups.length := by rw [← h.lookups_length]; exact hat
  have hsp : s.lookups[at'.val] = pendView p := by
    have : s.lookups[at'.val]? = some (pendView p) := by
      rw [h.lookups, List.getElem?_map, hp]; rfl
    rw [List.getElem?_eq_getElem hlen] at this
    exact Option.some.inj this
  let opt : Option U16 := if p.edns then some p.udp_size else none
  have hclk := h.clock
  obtain ⟨p2, hrec, hview, hrow2, hreq, hcur, hatt⟩ := record_spec hag p hrow h.capS h.capA j hj
    hnext hwork ⟨r, id, opt, st.now⟩ delay (by
      show st.now.val + delay.val ≤ U64.max
      unfold clockLimit at hclk; scalar_tac)
  -- The transmission, as the spec reads it.
  have ha : attemptView (currentView p) ⟨r, id, opt, st.now⟩ = udpAttempt s p r id := by
    cases hed : p.edns <;>
      simp [attemptView, udpAttempt, h.now, opt, pendView, hed, optView, DnsEngine.queryOpt]
  let R := sentRow cfg (pendView p) (udpAttempt s p r id) (epView (serverRow p j.val)) s.now
    delay.val
  have hview' : pendView p2 = R := by rw [hview, ha]; simp only [R, h.now]
  -- The credits.
  have hpc : DnsEngine.pendingCredits (pendView p) ≤ st.client_credits.val := by
    rw [h.credits]
    exact pending_le_credits s.lookups _ (by rw [← hsp]; exact List.getElem_mem hlen)
  have hrem : (pendView p).remaining = p.remaining.val := rfl
  have hcr : 3 ≤ st.client_credits.val := by
    unfold DnsEngine.pendingCredits at hpc; rw [hrem] at hpc; omega
  obtain ⟨c', hc', hc'v⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := st.client_credits)
    (y := 2#u64) (by scalar_tac))
  have hc'v' : c'.val = st.client_credits.val - 2 := by simp at hc'v; omega
  let st0 : Dns B L S A C Q P X :=
    { st with client_credits := c', lookups := { st.lookups with rows := st.lookups.rows.set slot p2 } }
  obtain ⟨cs, htouch, hcs⟩ := touch_any st0 h.connectionCount r
  let st1 : Dns B L S A C Q P X := { st0 with draw := none }
  let s1 : DnsEngine.State := { s with draws := s.draws.tail, lookups := s.lookups.set at'.val R }
  have hlive1 : live st1.lookups = (live st.lookups).set at'.val p2 :=
    live_set_at hlo at'.val hat slot hslot p2
  have hR : R.attempts = s.lookups[at'.val].attempts ++ [udpAttempt s p r id] := by
    rw [hsp]; rfl
  -- The new transmission's key is fresh.
  have hkey : attemptKey (udpAttempt s p r id) ∉ attemptKeys s.lookups := by
    intro hm
    simp only [attemptKeys, List.mem_flatMap, List.mem_map] at hm
    obtain ⟨q, hq, old, hold, hk⟩ := hm
    simp only [attemptKey, udpAttempt, Prod.mk.injEq] at hk
    exact hfresh q hq old hold hk.1.symm hk.2.symm
  have h1 : Rel cfg st1 s1 :=
    { agrees := h.agrees, capL := h.capL, capC := h.capC, capQ := h.capQ, capA := h.capA,
      capS := h.capS, ports := h.ports, clock := h.clock, tcpWait := h.tcpWait, hold := h.hold, replies := h.replies, now := h.now,
      zones := h.zones,
      asked := h.asked, askedOne := h.askedOne, askedHandles := h.askedHandles,
      askedBelow := h.askedBelow, nextHandle := h.nextHandle, rttsOk := h.rttsOk, rtts := h.rtts,
      rttValues := h.rttValues, idle := h.idle,
      draws := by
        show s.draws.tail = []
        rw [h.draws]; cases st.draw <;> rfl
      lookupsOk := ⟨hlo.count, hlo.nodup, hlo.bound⟩
      lookups := by
        show s.lookups.set at'.val R = (live st1.lookups).map pendView
        rw [hlive1, List.map_set, ← h.lookups, hview']
      lookupCount := by
        show (s.lookups.set at'.val R).length ≤ _
        rw [List.length_set]; exact h.lookupCount
      rows := by
        intro q hq
        rw [hlive1] at hq
        rcases List.mem_or_eq_of_mem_set hq with hq | rfl
        · exact h.rows q hq
        · exact hrow2
      handles := by
        show ((s.lookups.set at'.val R).map (·.request.handle)).Nodup
        have : (s.lookups.set at'.val R).map (·.request.handle) =
            s.lookups.map (·.request.handle) := by
          rw [List.map_set]
          have hh : R.request.handle = (s.lookups.map (·.request.handle))[at'.val]'(by
              simpa using hlen) := by
            rw [List.getElem_map, hsp]; rfl
          rw [hh, List.set_getElem_self]
        rw [this]; exact h.handles
      credits := by
        show c'.val = DnsEngine.clientCredits (s.lookups.set at'.val R)
        have hs := credits_set s.lookups at'.val hlen R
        rw [hsp] at hs
        have hRc : DnsEngine.pendingCredits R + 2 = DnsEngine.pendingCredits (pendView p) := by
          unfold DnsEngine.pendingCredits
          show 2 * ((pendView p).remaining - 1) + 1 + 2 = _
          rw [hrem]; omega
        rw [hc'v', h.credits]; omega
      connectionCount := h.connectionCount, connections := h.connections,
      openingCount := h.openingCount, opening := h.opening
      output := by
        obtain ⟨xs, hx, hs, hlv⟩ := h.output
        have hsame : ∀ i ∈ liveSlots st.lookups,
            ((st.lookups.rows.set slot p2).val[i.val]?).map currentView =
              (st.lookups.rows.val[i.val]?).map currentView := by
          intro i _
          rw [Array.set_val_eq, List.getElem?_set]
          by_cases hi : slot.val = i.val
          · rw [← hi, hrowp]
            simp [array_length, hslotL, currentView, hreq, hcur]
          · simp [hi]
        refine ⟨xs, hx, ?_, ?_⟩
        · show s.output = xs.map (outView cfg (st.lookups.rows.set slot p2))
          rw [hs, outView_congr hsame xs hlv]
        · intro o ho
          have := hlv o ho
          cases o with
          | Query r' id' slot' opt' =>
            obtain ⟨hin, q, hq, hk⟩ := this
            refine ⟨hin, ?_⟩
            show ∃ q', (st.lookups.rows.set slot p2).val[slot'.val]? = some q' ∧ _
            rw [Array.set_val_eq, List.getElem?_set]
            by_cases hi : slot.val = slot'.val
            · rw [← hi] at hq
              rw [hrowp] at hq
              cases hq
              refine ⟨p2, by simp [← hi, array_length, hslotL], ?_⟩
              rw [hview']
              show _ ∈ R.attempts.map attemptKey
              rw [hR, hsp, List.map_append]
              exact List.mem_append_left _ hk
            · exact ⟨q, by simp [hi, hq], hk⟩
          | Connect _ _ => trivial
          | Close _ => trivial
          | Failed _ _ => trivial
          | Respond _ _ => trivial
      keys := by
        show (attemptKeys (s.lookups.set at'.val R)).Nodup
        rw [(attemptKeys_set_perm s.lookups at'.val hlen R _ hR).nodup_iff]
        refine List.nodup_append.mpr ⟨h.keys, List.nodup_singleton _, ?_⟩
        intro x hx y hy
        rw [List.mem_singleton.mp hy]
        intro he; rw [he] at hx; exact hkey hx }
  have hcs1 := hcs s1 h.now h.connections
  have h2 := rel_touch h1 r cs hcs1
  -- The query, queued.
  have hs16 : (UScalar.cast .U16 slot) = st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := hlo.count; omega) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hslot]
    apply Nat.mod_eq_of_lt
    have := (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := hlo.count; omega)).hBounds
    simpa using this
  have hlive2 : QueryLive (B := B) ({ st1 with connections := cs } : Dns B L S A C Q P X).lookups
      ((.Query r id (UScalar.cast .U16 slot) opt : Queued B)) := by
    refine ⟨by rw [hs16, ← hget]; exact List.getElem_mem hl, p2, ?_, ?_⟩
    · show (st.lookups.rows.set slot p2).val[(UScalar.cast .U16 slot).val]? = some p2
      rw [Array.set_val_eq, show (UScalar.cast .U16 slot).val = slot.val by
        rw [hs16, hslot]]
      simp [array_length, hslotL]
    · rw [hview']
      show _ ∈ R.attempts.map attemptKey
      exact List.mem_map.mpr ⟨udpAttempt s p r id, by simp [R, sentRow], rfl⟩
  have room : ∀ xs, QueueProofs.Holds ({ st1 with connections := cs } : Dns B L S A C Q P X).output
      xs → xs.length < Q.val := by
    intro xs hx
    have := retained_eq h xs hx
    have := h.capQ
    omega
  obtain ⟨q', runq, hq⟩ := enqueue_spec h2 _ hlive2 room
  have hout : outView (B := B) cfg ({ st1 with connections := cs } : Dns B L S A C Q P X).lookups.rows
      (.Query r id (UScalar.cast .U16 slot) opt) =
      .query (udpAttempt s p r id).route (DnsEngine.queryMessage (udpAttempt s p r id)) := by
    show DnsEngine.Output.query (routeView r) (DnsEngine.queryMessage ⟨routeView r, fin16 id,
      slotQuestion (st.lookups.rows.set slot p2) (UScalar.cast .U16 slot), optView opt, 0⟩) = _
    have hq16 : slotQuestion (st.lookups.rows.set slot p2) (UScalar.cast .U16 slot) =
        (pendView p).current := by
      unfold slotQuestion
      rw [Array.set_val_eq, show (UScalar.cast .U16 slot).val = slot.val by rw [hs16, hslot]]
      simp [array_length, hslotL, currentView, pendView, hreq, hcur]
    rw [hq16]
    simp only [udpAttempt, opt]
    cases hed : p.edns <;> simp [pendView, hed, optView, DnsEngine.queryOpt, DnsEngine.queryMessage]
  have hmap : s.lookups.map (fun x => if x.request.handle = (pendView p).request.handle then
      R else x) = s.lookups.set at'.val R := by
    have := map_handle_set s.lookups at'.val hlen h.handles R
    rw [hsp] at this
    exact this
  have hsent : DnsEngine.sentState cfg s (pendView p) (udpAttempt s p r id)
      (epView (serverRow p j.val)) delay.val =
      DnsEngine.enqueue (DnsEngine.touch s1 (routeView r))
        (.query (udpAttempt s p r id).route (DnsEngine.queryMessage (udpAttempt s p r id))) := by
    unfold DnsEngine.sentState
    simp only [s1]
    rw [← hmap]
    rfl
  refine ⟨{ ({ st1 with connections := cs } : Dns B L S A C Q P X) with output := q' }, ?_, ?_, ?_⟩
  · simp only [st0, st1, opt] at htouch runq hrec
    cases hed : p.edns <;> simp only [hed, Bool.false_eq_true, ↓reduceIte] at htouch runq hrec <;>
      simp [tick.Dns.send, hslotL', index_ok _ _ hslotL, hpe, Array.index_mut_usize, hc', hed,
        hrec, htouch, lift, runq] <;> simp [st0, st1]
  · rw [hsent, ← hout]; exact hq
  · rw [hsent]
    simp only [DnsEngine.enqueue, touch_lookups]
    rfl

end DnsEngineRust

#print axioms DnsEngineRust.touch_spec
#print axioms DnsEngineRust.send_spec
