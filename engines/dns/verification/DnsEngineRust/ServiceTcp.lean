import DnsEngineRust.Tcp

/-! # Tick, part 6: one due TCP lookup serviced

* `start_open_spec`: `Dns::start_open` is the spec's `startOpen`: one open
  from `local` to `remote`, waited for `tcp_wait`, one unit of the
  lookup's work, and a `Connect` output.
* `service_tcp_spec`: `Dns::service_tcp`, for a due TCP lookup that has a
  next server, is one spec `ServiceOne` step, and each branch proves the
  premise of the exact constructor that allows what the Rust did:
  `awaitEntropy`, `discardDraw` and `send` when a next server has a
  connection (`tcp_server_view`, `tcp_route_view`, and a send of the
  spec's shape exists by `Ports.sendShape_tcp_exists`); otherwise
  `waitingOpen`, `open` or `resourceFailure` (`open_choice_spec`).
  `ServiceOne.busyConnection` never applies: with a connection to a next
  server a send of the spec's shape always exists (a free ID, by the
  counting argument of `Ports`). `ServiceOne.absent` never applies: the
  lookup serviced is in the list. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- A map that rewrites the row with one handle, over rows with distinct
handles, rewrites one position. -/
theorem map_handle_set_f (l : List DnsEngine.Pending) (k : Nat) (hk : k < l.length)
    (hn : (l.map (·.request.handle)).Nodup) (f : DnsEngine.Pending → DnsEngine.Pending) :
    l.map (fun y => if y.request.handle = l[k].request.handle then f y else y) =
      l.set k (f l[k]) := by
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

/-- Rewriting a row without touching its transmissions keeps the keys. -/
theorem attemptKeys_set_same (l : List DnsEngine.Pending) (k : Nat) (hk : k < l.length)
    (x : DnsEngine.Pending) (hx : x.attempts = l[k].attempts) :
    attemptKeys (l.set k x) = attemptKeys l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons y ys ih =>
    cases k with
    | zero => simp only [List.set_cons_zero, attemptKeys, List.flatMap_cons]; simp_all
    | succ k =>
      simp only [List.set_cons_succ, attemptKeys, List.flatMap_cons] at ih ⊢
      rw [ih k (by simpa using hk) (by simpa using hx)]

/-- `Dns::start_open` for the live lookup at position `at` (slot `slot`)
with work left: the engine makes the spec's `startOpen`, and the
lookups change at that position only. The open table has room: the
retained credits count every open, and the lookup's own credits are at
least three. -/
theorem start_open_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (hwork : 0 < p.remaining.val) (l e : Endpoint) :
    ∃ st', tick.Dns.start_open st slot l e = ok st' ∧
      Rel cfg st' (DnsEngine.startOpen cfg s (pendView p) (epView l) (epView e)) ∧
      (DnsEngine.startOpen cfg s (pendView p) (epView l) (epView e)).lookups =
        s.lookups.set at'.val { pendView p with remaining := (pendView p).remaining - 1 } ∧
      DnsEngine.retainedCredits (DnsEngine.startOpen cfg s (pendView p) (epView l) (epView e)) =
        DnsEngine.retainedCredits s := by
  have hag := h.agrees
  have hlo := h.lookupsOk
  have hplive : p ∈ live st.lookups := List.mem_of_getElem? hp
  have hrow := h.rows p hplive
  obtain ⟨hslotL, hpe, hrowp, hlen, hsp⟩ := row_at h at' hat slot hslot hp
  have hslotL' : slot < L := by scalar_tac
  have hrem : (pendView p).remaining = p.remaining.val := rfl
  -- The credits, and room in the open table.
  have hpc : DnsEngine.pendingCredits (pendView p) ≤ st.client_credits.val := by
    rw [h.credits]
    exact pending_le_credits s.lookups _ (by rw [← hsp]; exact List.getElem_mem hlen)
  have hcr : 3 ≤ st.client_credits.val := by
    unfold DnsEngine.pendingCredits at hpc; rw [hrem] at hpc; omega
  obtain ⟨xs, hx, _, _⟩ := h.output
  have hret := retained_eq h xs hx
  have hcapC := h.capC
  have hoc : st.opening_count.val < C.val := by omega
  have hoc' : st.opening_count < C := by scalar_tac
  -- The open's deadline.
  have hclk := h.clock
  have htw := h.tcpWait
  obtain ⟨dl, hdl, hdlv⟩ := u64_add st.now st.config.tcp_wait (by
    unfold clockLimit at hclk htw; scalar_tac)
  let o : Open := { «local» := l, remote := e, deadline := dl }
  obtain ⟨oc1, hoadd, hoc1⟩ := add_one_ok st.opening_count (by scalar_tac)
  -- The row, one unit of work less.
  obtain ⟨r', hr', hr'v⟩ := TableProofs.ok_of_spec (U32.sub_spec (x := p.remaining)
    (y := 1#u32) (by scalar_tac))
  have hr'v' : r'.val = p.remaining.val - 1 := by simp at hr'v; omega
  let p2 : Pending S A := { p with remaining := r' }
  have hrow2 : RowOk cfg p2 := { hrow with work := by have := hrow.work; simp only [p2]; omega }
  let R : DnsEngine.Pending := { pendView p with remaining := (pendView p).remaining - 1 }
  have hview2 : pendView p2 = R := by
    simp only [p2, R, pendView, hr'v']
    rfl
  obtain ⟨c', hc', hc'v⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := st.client_credits)
    (y := 2#u64) (by scalar_tac))
  have hc'v' : c'.val = st.client_credits.val - 2 := by simp at hc'v; omega
  let st1 : Dns B L S A C Q P X :=
    { st with
      opening_count := oc1
      client_credits := c'
      lookups := { st.lookups with rows := st.lookups.rows.set slot p2 }
      opening := st.opening.set st.opening_count o }
  let s1 : DnsEngine.State :=
    { s with
      opening := s.opening ++ [(epView l, epView e, s.now + cfg.tcpWait)]
      lookups := s.lookups.set at'.val R }
  have hlive1 : live st1.lookups = (live st.lookups).set at'.val p2 :=
    live_set_at hlo at'.val hat slot hslot p2
  have hR : R.attempts = s.lookups[at'.val].attempts := by rw [hsp]
  have h1 : Rel cfg st1 s1 :=
    { agrees := h.agrees, capL := h.capL, capC := h.capC, capQ := h.capQ, capA := h.capA,
      capS := h.capS, ports := h.ports, clock := h.clock, tcpWait := h.tcpWait, hold := h.hold, replies := h.replies, now := h.now,
      zones := h.zones, asked := h.asked, askedOne := h.askedOne, askedHandles := h.askedHandles,
      askedBelow := h.askedBelow, nextHandle := h.nextHandle, rttsOk := h.rttsOk,
      rtts := h.rtts, rttValues := h.rttValues, idle := h.idle, draws := h.draws,
      lookupsOk := ⟨hlo.count, hlo.nodup, hlo.bound⟩
      lookups := by
        show s.lookups.set at'.val R = (live st1.lookups).map pendView
        rw [hlive1, List.map_set, ← h.lookups, hview2]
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
            rw [List.getElem_map, hsp]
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
      openingCount := by show oc1.val ≤ C.val; omega
      opening := by
        show s.opening ++ _ = ((st.opening.set st.opening_count o).val.take oc1.val).map openView
        rw [Array.set_val_eq, hoc1, take_set_succ _ _ _ (by rw [array_length]; exact hoc),
          List.map_append, ← h.opening]
        simp only [List.map_cons, List.map_nil, openView, o, hdlv, h.now, hag.tcpWait]
      output := by
        obtain ⟨xs, hx, hs, hlv⟩ := h.output
        have hsame : ∀ i ∈ liveSlots st.lookups,
            ((st.lookups.rows.set slot p2).val[i.val]?).map currentView =
              (st.lookups.rows.val[i.val]?).map currentView := by
          intro i _
          rw [Array.set_val_eq, List.getElem?_set]
          by_cases hi : slot.val = i.val
          · rw [← hi, hrowp]
            simp [array_length, hslotL, currentView, p2]
          · simp [hi]
        refine ⟨xs, hx, ?_, ?_⟩
        · show s.output = xs.map (outView cfg (st.lookups.rows.set slot p2))
          rw [hs, outView_congr hsame xs hlv]
        · intro q hq
          have := hlv q hq
          cases q with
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
              exact hk
            · exact ⟨q, by simp [hi, hq], hk⟩
          | Connect _ _ => trivial
          | Close _ => trivial
          | Failed _ _ => trivial
          | Respond _ _ => trivial
      keys := by
        show (attemptKeys (s.lookups.set at'.val R)).Nodup
        rw [attemptKeys_set_same s.lookups at'.val hlen R hR]
        exact h.keys }
  -- The connect, queued.
  have room : ∀ xs, QueueProofs.Holds st1.output xs → xs.length < Q.val := by
    intro xs' hx'
    have := QueueProofs.holds_unique st.output xs' xs hx' hx
    subst this
    have := h.capQ
    omega
  obtain ⟨q', runq, hq⟩ := enqueue_spec h1 (.Connect l e) trivial room
  have hmap : s.lookups.map (fun x => if x.request.handle = (pendView p).request.handle then
      { x with remaining := x.remaining - 1 } else x) = s.lookups.set at'.val R := by
    have := map_handle_set_f s.lookups at'.val hlen h.handles
      (fun x => { x with remaining := x.remaining - 1 })
    rw [hsp] at this
    exact this
  have hstart : DnsEngine.startOpen cfg s (pendView p) (epView l) (epView e) =
      DnsEngine.enqueue s1 (.connect (epView l) (epView e)) := by
    unfold DnsEngine.startOpen
    simp only [s1]
    rw [hmap]
  refine ⟨{ st1 with output := q' }, ?_, ?_, ?_, ?_⟩
  · simp only [st1] at runq
    simp [tick.Dns.start_open, hoc', hdl, update_ok _ _ _ hoc, hoadd, index_ok _ _ hslotL, hpe,
      hr', Array.index_mut_usize, hc', runq, o, p2]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hstart]; exact hq
  · rw [hstart]; rfl
  · rw [hstart]
    have hs := credits_set s.lookups at'.val hlen R
    rw [hsp] at hs
    have hRc : DnsEngine.pendingCredits R + 2 = DnsEngine.pendingCredits (pendView p) := by
      unfold DnsEngine.pendingCredits
      show 2 * ((pendView p).remaining - 1) + 1 + 2 = _
      rw [hrem]; omega
    unfold DnsEngine.retainedCredits DnsEngine.enqueue
    simp only [s1, List.length_append, List.length_singleton]
    omega

/-- `Dns::service_tcp` for the due TCP lookup at list position `at` (slot
`slot`), before its deadline and with work left, under the spec's `all`
test: one `ServiceOne` step of the spec, from `s` to a state related to
the engine's. Only that lookup's row changes, or it leaves the list. -/
theorem service_tcp_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (hdead : s.now < (pendView p).request.deadline) (hdue : (pendView p).next ≤ s.now)
    (hwork : 0 < (pendView p).remaining) (htcp : p.tcp = true) :
    ∃ gone st' s', tick.Dns.service_tcp st at' slot (allInSpec cfg p) = ok (gone, st') ∧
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
  have htcp' : (pendView p).tcp = true := htcp
  have hsame : s.lookups = s.lookups.set at'.val (pendView p) := by
    rw [← hsp, List.set_getElem_self]
  obtain ⟨b, hb, hbv⟩ := tcp_server_view h slot hrowp hplive
  cases b with
  | true =>
    -- A next server has a connection: a send of the spec's shape exists.
    obtain ⟨e0, hne0, c0, hc0, hcl0, hre0⟩ := hbv.mp rfl
    have hex : ∃ e a d, DnsEngine.SendShape cfg s (pendView p) e a d :=
      ⟨e0, Ports.sendShape_tcp_exists hmem hdead hdue hwork htcp' hne0 hc0 hcl0 hre0
        h.lookupCount h.attemptsWork h.ports⟩
    cases hd : st.draw with
    | none =>
      refine ⟨false, st, s, ?_, ?_, h, rfl, bound, (fun hf => by cases hf),
        fun _ => ⟨pendView p, hsame⟩⟩
      · simp [tick.Dns.service_tcp, hb, hd]
      · exact DnsEngine.ServiceOne.awaitEntropy s (by rw [h.draws, hd]; rfl) hex
    | some dr =>
      obtain ⟨id, port⟩ := dr
      have hdraws : s.draws = [(fin16 id, fin16 port)] := by rw [h.draws, hd]; rfl
      obtain ⟨o, ho, hnone, hsome⟩ :=
        tcp_route_view h slot hrowp hplive id port hd hdead hdue hwork htcp
      cases o with
      | none =>
        refine ⟨false, { st with draw := none }, { s with draws := [] }, ?_, ?_,
          { h with draws := rfl }, rfl, bound, (fun hf => by cases hf),
          fun _ => ⟨pendView p, hsame⟩⟩
        · simp [tick.Dns.service_tcp, hb, hd, ho]
        · exact DnsEngine.ServiceOne.discardDraw s _ [] hdraws hex (hnone.mp rfl)
      | some jk =>
        obtain ⟨j, key⟩ := jk
        obtain ⟨hj, hallowed⟩ := hsome j key rfl
        have hcopy := hallowed
        obtain ⟨⟨_, _, _, _, hns, _, _, _, ⟨hfr, _⟩, _⟩, _⟩ := hcopy
        have hnext : isNextAt cfg.retryLimit p (allInSpec cfg p) j.val = true :=
          (isNextAt_iff hok hS j.val hj).mpr hns
        have htw := h.tcpWait
        obtain ⟨st', hsend, hrel, hlk⟩ := send_spec h bound at' hat slot hslot hp j hj hnext
          hwork (.Tcp key) id st.config.tcp_wait (by unfold clockLimit at htw; omega)
          (fun q hq old hold hr => hfr q hq old hold hr)
        rw [hag.tcpWait] at hrel hlk
        obtain ⟨hout, hask, hcon, hop, hnow⟩ := sentState_parts cfg s (pendView p)
          (udpAttempt s p (.Tcp key) id) (epView (serverRow p j.val)) cfg.tcpWait
        have hret := retained_sent s _ at'.val hlen _ (by
            rw [hsp]; simp only [sentRow]; omega) hlk hout hask hcon hop
        refine ⟨false, st', _, ?_, DnsEngine.ServiceOne.send s _ _ _ hallowed, hrel, hnow,
          by omega, (fun hf => by cases hf), fun _ => ⟨_, hlk⟩⟩
        simp [tick.Dns.service_tcp, hb, hd, ho, hsend]
  | false =>
    -- No next server has a connection.
    have hnoconn : ∀ e, DnsEngine.NextServer cfg (pendView p) e →
        DnsEngine.hasConnection s e = false := by
      intro e hne
      cases hc : DnsEngine.hasConnection s e with
      | false => rfl
      | true =>
        exfalso
        unfold DnsEngine.hasConnection at hc
        obtain ⟨c, hc, hcc⟩ := List.any_eq_true.mp hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hcc
        have := hbv.mpr ⟨e, hne, c, hc, hcc.1, hcc.2⟩
        cases this
    have hnoshape : ¬ ∃ e a d, DnsEngine.SendShape cfg s (pendView p) e a d := by
      rintro ⟨e, a, d, _, _, _, _, hne, _, _, _, _, hroute⟩
      revert hroute
      cases a.route with
      | udp l r => intro hroute; rw [htcp'] at hroute; cases hroute.1
      | tcp key =>
        intro hroute
        obtain ⟨_, _, c, hc, _, hcl, hre⟩ := hroute
        have := hbv.mpr ⟨e, hne, c, hc, hcl, hre⟩
        cases this
    have hopening : ∀ e, ((st.opening.val.take st.opening_count.val).map openView).any
        (fun (_, r, _) => r == e) = DnsEngine.hasOpening s e := by
      intro e; unfold DnsEngine.hasOpening; rw [h.opening]
    obtain ⟨r, hr, hpost⟩ := open_choice_spec hag hok hS st.opening st.opening_count
      h.openingCount
    cases r with
    | Wait =>
      obtain ⟨e, hne, hop⟩ := hpost
      refine ⟨false, st, s, ?_, ?_, h, rfl, bound, (fun hf => by cases hf),
        fun _ => ⟨pendView p, hsame⟩⟩
      · simp [tick.Dns.service_tcp, hb, hidx, hr]
      · exact DnsEngine.ServiceOne.waitingOpen s e hmem hdue htcp' hne (hnoconn e hne)
          (by rw [← hopening]; exact hop)
    | Open l e =>
      obtain ⟨hne, hl, hfam, hop⟩ := hpost
      obtain ⟨st', hrun, hrel, hlk, hret⟩ := start_open_spec h bound at' hat slot hslot hp
        hwork l e
      refine ⟨false, st', _, ?_, ?_, hrel, rfl, by rw [hret]; exact bound,
        (fun hf => by cases hf), fun _ => ⟨_, hlk⟩⟩
      · simp [tick.Dns.service_tcp, hb, hidx, hr, hrun]
      · exact DnsEngine.ServiceOne.open s (epView l) (epView e) hmem hdue htcp' hne hl hfam
          (hnoconn _ hne) (by rw [← hopening]; exact hop)
    | Nothing =>
      have hat' := hat
      obtain ⟨p0, st', hp0, hfin, hrel, hlive', hret⟩ := finish_spec h bound at' hat .Exhausted
      rw [hp] at hp0
      cases hp0
      refine ⟨true, st', _, ?_, ?_, hrel, finish_now _ _ _, le_trans hret bound, ?_,
        (fun hf => by cases hf)⟩
      · simp [tick.Dns.service_tcp, hb, hidx, hr, hfin]
      · exact DnsEngine.ServiceOne.resourceFailure s hmem hdue hnoshape (Or.inr hpost)
      · intro _
        rw [hrel.lookups, hlive', map_eraseIdx, ← h.lookups]

end DnsEngineRust

#print axioms DnsEngineRust.start_open_spec
#print axioms DnsEngineRust.service_tcp_spec
