import DnsEngineRust.Send

/-! # Tick, part 4: one due UDP lookup serviced

`service_udp_spec`: `Dns::service_udp`, for a due UDP lookup that has a
next server, is one spec `ServiceOne` step, and each branch proves the
premise of the exact constructor that allows what the Rust did:

* no next server has a source of its family (`has_route` false): the
  lookup finishes `exhausted`, `ServiceOne.resourceFailure`, since then no
  send of the spec's shape exists (`Ports.udp_shape_iff`);
* no draw: nothing happens, `ServiceOne.awaitEntropy`;
* a draw that gives no fresh send (`udp_route` none): the draw is used up,
  `ServiceOne.discardDraw`, since then no `SendAllowed` exists
  (`udp_route_view`);
* otherwise the query is sent, `ServiceOne.send`, with the remembered-RTT
  delay (`route_delay_spec`) and the engine's `send` (`send_spec`).

The step keeps the retained credits within the budget, the clock, and
every lookup row but the one serviced, so the pass over the lookups
(`service_spec`) can go on from the next position. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- `sentState` queues one output and leaves the server queries, the
connection count and the opens as they were. -/
theorem sentState_parts (cfg : DnsEngine.Config) (s : DnsEngine.State) (p : DnsEngine.Pending)
    (a : DnsEngine.Attempt) (e : Dns.Endpoint) (delay : Nat) :
    (DnsEngine.sentState cfg s p a e delay).output.length = s.output.length + 1 ∧
      (DnsEngine.sentState cfg s p a e delay).asked = s.asked ∧
      (DnsEngine.sentState cfg s p a e delay).connections.length = s.connections.length ∧
      (DnsEngine.sentState cfg s p a e delay).opening = s.opening ∧
      (DnsEngine.sentState cfg s p a e delay).now = s.now := by
  unfold DnsEngine.sentState DnsEngine.enqueue
  cases a.route <;> simp [DnsEngine.touch]

/-- A send gives back two credits of its lookup's work and takes one for
the queued query, so the retained credits go down by one. -/
theorem retained_sent (s s' : DnsEngine.State) (k : Nat) (hk : k < s.lookups.length)
    (row : DnsEngine.Pending) (hrem : row.remaining + 1 = s.lookups[k].remaining)
    (hl : s'.lookups = s.lookups.set k row) (ho : s'.output.length = s.output.length + 1)
    (ha : s'.asked = s.asked) (hc : s'.connections.length = s.connections.length)
    (hop : s'.opening = s.opening) :
    DnsEngine.retainedCredits s' + 1 = DnsEngine.retainedCredits s := by
  have := credits_set s.lookups k hk row
  unfold DnsEngine.retainedCredits
  rw [hl, ho, ha, hc, hop]
  unfold DnsEngine.pendingCredits at this
  omega

/-- The live row at list position `at` is the row in its slot, and the
spec lookup there is its view. -/
theorem row_at {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p) :
    ∃ hslotL : slot.val < L.val,
      st.lookups.rows.val[slot.val]'(by rw [array_length]; exact hslotL) = p ∧
      st.lookups.rows.val[slot.val]? = some p ∧
      ∃ hlen : at'.val < s.lookups.length, s.lookups[at'.val] = pendView p := by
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
  have hlen : at'.val < s.lookups.length := by rw [← h.lookups_length]; exact hat
  refine ⟨hslotL, ?_, hrowp, hlen, ?_⟩
  · rw [List.getElem?_eq_getElem (by rw [array_length]; exact hslotL)] at hrowp
    exact Option.some.inj hrowp
  · have : s.lookups[at'.val]? = some (pendView p) := by
      rw [h.lookups, List.getElem?_map, hp]; rfl
    rw [List.getElem?_eq_getElem hlen] at this
    exact Option.some.inj this

/-- `Dns::service_udp` for the due UDP lookup at list position `at` (slot
`slot`), before its deadline and with work left, under the spec's `all`
test: one `ServiceOne` step of the spec, from `s` to a state related to
the engine's. Only that lookup's row changes, or it leaves the list. -/
theorem service_udp_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (hdead : s.now < (pendView p).request.deadline) (hdue : (pendView p).next ≤ s.now)
    (hwork : 0 < (pendView p).remaining) (hudp : p.tcp = false) :
    ∃ gone st' s', tick.Dns.service_udp st at' slot (allInSpec cfg p) = ok (gone, st') ∧
      DnsEngine.ServiceOne cfg (pendView p) s s' ∧ Rel cfg st' s' ∧ s'.now = s.now ∧
      DnsEngine.retainedCredits s' ≤ cfg.maxRetained ∧
      (gone = true → s'.lookups = s.lookups.eraseIdx at'.val) ∧
      (gone = false → ∃ p', s'.lookups = s.lookups.set at'.val p') := by
  have hag := h.agrees
  have hplive : p ∈ live st.lookups := List.mem_of_getElem? hp
  have hok := h.rows p hplive
  have hS := h.capS
  obtain ⟨hslotL, hpe, hrowp, hlen, hsp⟩ := row_at h at' hat slot hslot hp
  have hidx : Array.index_usize st.lookups.rows slot = ok p := by
    rw [index_ok _ _ hslotL, hpe]
  have hmem : pendView p ∈ s.lookups := by rw [← hsp]; exact List.getElem_mem hlen
  have hudp' : (pendView p).tcp = false := hudp
  have hshape := Ports.udp_shape_iff hmem hdead hdue hwork hudp' h.lookupCount
    h.attemptsWork h.ports
  have hsame : s.lookups = s.lookups.set at'.val (pendView p) := by
    rw [← hsp, List.set_getElem_self]
  obtain ⟨b, hb, hbv⟩ := has_route_spec_view hag hok hS
  cases b with
  | false =>
    -- No next server has a source of its family: nothing can be sent.
    obtain ⟨p0, st', hp0, hfin, hrel, hlive', hret⟩ := finish_spec h bound at' hat .Exhausted
    rw [hp] at hp0
    cases hp0
    refine ⟨true, st', _, ?_, ?_, hrel, finish_now _ _ _, le_trans hret bound, ?_,
      (fun hf => by cases hf)⟩
    · simp only [tick.Dns.service_udp, hidx, hb, bind_ok, Bool.false_eq_true, ↓reduceIte, hfin]
    · exact DnsEngine.ServiceOne.resourceFailure s hmem hdue
        (fun hx => by have := hbv.mpr (hshape.mp hx); cases this) (Or.inl hudp')
    · intro _
      rw [hrel.lookups, hlive', map_eraseIdx, ← h.lookups]
  | true =>
    have hex : ∃ e a d, DnsEngine.SendShape cfg s (pendView p) e a d := hshape.mpr (hbv.mp rfl)
    cases hd : st.draw with
    | none =>
      -- A send is possible but there is no draw: wait for one.
      refine ⟨false, st, s, ?_, ?_, h, rfl, bound, (fun hf => by cases hf),
        fun _ => ⟨pendView p, hsame⟩⟩
      · simp only [tick.Dns.service_udp, hidx, hb, bind_ok, ↓reduceIte, hd]
      · exact DnsEngine.ServiceOne.awaitEntropy s (by rw [h.draws, hd]; rfl) hex
    | some dr =>
      obtain ⟨id, port⟩ := dr
      have hdraws : s.draws = [(fin16 id, fin16 port)] := by rw [h.draws, hd]; rfl
      obtain ⟨o, ho, hnone, hsome⟩ :=
        udp_route_view h slot hrowp hplive id port hd hdead hdue hwork hudp
      cases o with
      | none =>
        -- The draw gives no fresh send: use it up.
        refine ⟨false, { st with draw := none }, { s with draws := [] }, ?_, ?_,
          { h with draws := rfl }, rfl, bound, (fun hf => by cases hf),
          fun _ => ⟨pendView p, hsame⟩⟩
        · simp [tick.Dns.service_udp, hidx, hb, hd, ho]
        · exact DnsEngine.ServiceOne.discardDraw s _ [] hdraws hex (hnone.mp rfl)
      | some jr =>
        obtain ⟨j, r⟩ := jr
        obtain ⟨hj, l, hrv, hallow⟩ := hsome j r rfl
        cases r with
        | Tcp key => simp [routeView] at hrv
        | Udp lo re =>
          -- The route is a send the spec allows, with the delay the engine arms.
          simp only [routeView, DnsEngine.Route.udp.injEq] at hrv
          obtain ⟨hlo, hre⟩ := hrv
          obtain ⟨d, hdl, hdok, hdb⟩ := route_delay_spec h lo re
          have hallowed := hallow d.val (by rw [← hlo, ← hre]; exact hdok)
          have hcopy := hallowed
          obtain ⟨⟨_, _, _, _, hns, _, _, _, ⟨hfr, _⟩, _⟩, _⟩ := hcopy
          have hnext : isNextAt cfg.retryLimit p (allInSpec cfg p) j.val = true :=
            (isNextAt_iff hok hS j.val hj).mpr hns
          obtain ⟨st', hsend, hrel, hlk⟩ := send_spec h bound at' hat slot hslot hp j hj hnext
            hwork (.Udp lo re) id d hdb (fun q hq old hold hr => hfr q hq old hold hr)
          obtain ⟨hout, hask, hcon, hop, hnow⟩ := sentState_parts cfg s (pendView p)
            (udpAttempt s p (.Udp lo re) id) (epView (serverRow p j.val)) d.val
          have hret := retained_sent s _ at'.val hlen _ (by
              rw [hsp]; simp only [sentRow]; omega) hlk hout hask hcon hop
          refine ⟨false, st', _, ?_, DnsEngine.ServiceOne.send s _ _ _ hallowed, hrel, hnow,
            by omega, (fun hf => by cases hf), fun _ => ⟨_, hlk⟩⟩
          simp [tick.Dns.service_udp, hidx, hb, hd, ho, hdl, hsend]

end DnsEngineRust

#print axioms DnsEngineRust.service_udp_spec
