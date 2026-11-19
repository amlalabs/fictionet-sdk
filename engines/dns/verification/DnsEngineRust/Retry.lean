import DnsEngineRust.Reduce

/-! # The retries a reply's header decides (step 4)

* `restart_spec`: `retry::Dns::restart` drops the queued queries naming
  the lookup's slot and empties its transmissions, due now.
* `retry_classic_spec`: `retry::Dns::retry_classic` on a live lookup is
  the spec's `retryClassic` (RFC 6891 section 6.2.2: ask again without OPT,
  in a new round, for one unit of work).
* `retry_tcp_spec`: `retry::Dns::retry_tcp` on a live lookup and one of
  its servers is the spec's `retryTcp` at that server (RFC 2181 section 9,
  RFC 7766 section 5).

Each is stated for any spec state the engine relates to: the reply step
applies them after `recordRtt`, which changes only the RTT cache. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- The slot as the query tag `restart` drops by: the order entry. -/
theorem cast_slot (slot : Usize) (o : U16) (ho : o.val = slot.val) : UScalar.cast .U16 slot = o := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, ← ho]
  apply Nat.mod_eq_of_lt
  have : o.val < 2 ^ 16 := by scalar_tac
  simpa [ho] using this

/-- The engine with row `x` written into slot `slot`. -/
def withRow (st : Dns B L S A C Q P X) (slot : Usize) (x : Pending S A) : Dns B L S A C Q P X :=
  { st with lookups := { st.lookups with rows := st.lookups.rows.set slot x } }

/-- The row `restart` writes: no transmission, due at `now`. -/
def restartRow (now : U64) (p : Pending S A) : Pending S A :=
  { p with attempt_count := 0#usize, next := now }

/-- `retry::Dns::restart` on slot `slot`, holding row `p`: the queued
queries naming the slot (`o`) leave the queue, and the row has no
transmission and is due now. -/
theorem restart_spec (st : Dns B L S A C Q P X) (slot : Usize) (hslotL : slot.val < L.val)
    {p : Pending S A} (hpe : st.lookups.rows.val[slot.val]'(by rw [array_length]; exact hslotL) = p)
    (o : U16) (ho : o.val = slot.val) (xs : List (Queued B))
    (hx : QueueProofs.Holds st.output xs) :
    ∃ q', retry.Dns.restart st slot = ok (withRow { st with output := q' } slot (restartRow st.now p)) ∧
      QueueProofs.Holds q' (xs.filter fun y => !queryFor o y) := by
  obtain ⟨q', hdrop, hq'⟩ := drop_outputs_spec (table.QueryFor.Insts.Fictionet_engine_dnsTableTestQueued B)
    o st.output (queryFor o) (queryFor_test o) xs hx
  refine ⟨q', ?_, hq'⟩
  simp [retry.Dns.restart, lift, cast_slot slot o ho, hdrop, Array.index_mut_usize,
    index_ok _ _ hslotL, hpe, withRow, restartRow]

/-- The row the spec's `retryClassic` writes. -/
def classicRow (now : Nat) (p : DnsEngine.Pending) : DnsEngine.Pending :=
  { p with edns := false, attempts := [], next := now, remaining := p.remaining - 1, round := [], preferred := none }

/-- The row the spec's `retryTcp` writes. -/
def tcpRow (now : Nat) (p : DnsEngine.Pending) (e : Dns.Endpoint) : DnsEngine.Pending :=
  { p with tcp := true, preferred := some e, next := now, attempts := [], remaining := p.remaining - 1 }

theorem retryClassic_eq (s : DnsEngine.State) (p : DnsEngine.Pending) :
    DnsEngine.retryClassic s p =
      { s with output := s.output.filter (keepQuery p),
               lookups := s.lookups.map fun x =>
                 if x.request.handle = p.request.handle then classicRow s.now p else x } := rfl

theorem retryTcp_eq (s : DnsEngine.State) (p : DnsEngine.Pending) (e : Dns.Endpoint) :
    DnsEngine.retryTcp s p e =
      { s with output := s.output.filter (keepQuery p),
               lookups := s.lookups.map fun x =>
                 if x.request.handle = p.request.handle then tcpRow s.now p e else x } := rfl

/-- The common part of the two retries: the slot's row restarted, a field
rewrite `f` that keeps the request, the current name, the work and the
transmissions, and one unit of work spent. -/
theorem retry_with {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (f : Pending S A → Pending S A)
    (hf : ∀ x, (f x).request = x.request ∧ (f x).current = x.current ∧
      (f x).remaining = x.remaining ∧ (f x).attempt_count = x.attempt_count)
    (hfrow : ∀ x : Pending S A, RowOk cfg x → x.request = p.request → RowOk cfg (f x))
    (call : Dns B L S A C Q P X → Usize → Result (Dns B L S A C Q P X))
    (hcall : ∀ st1 : Dns B L S A C Q P X, ∀ (hs : slot.val < L.val),
      call st1 slot = (do
        let st2 ← retry.Dns.restart st1 slot
        retry.Dns.spend (withRow st2 slot (f (st2.lookups.rows.val[slot.val]'(by
          rw [array_length]; exact hs)))) slot)) :
    ∃ (r' : U32) (st' : Dns B L S A C Q P X), call st slot = ok st' ∧
      r'.val = p.remaining.val - 1 ∧
      Rel cfg st' { s with output := s.output.filter (keepQuery (pendView p)), lookups := s.lookups.set at'.val (pendView { f (restartRow st.now p) with remaining := r' }) } := by
  have hlo := h.lookupsOk
  obtain ⟨hslotL, hpe, hrowp, hlen, hsp⟩ := row_at h at' hat slot hslot hp
  have hrow := h.rows p (List.mem_of_getElem? hp)
  have hpc : DnsEngine.pendingCredits (pendView p) ≤ st.client_credits.val := by
    rw [h.credits]
    exact pending_le_credits s.lookups _ (by rw [← hsp]; exact List.getElem_mem hlen)
  have hatN : at'.val < st.lookups.order.val.length := by
    rw [array_length]; have := hlo.count; omega
  let o : U16 := st.lookups.order.val[at'.val]'hatN
  have ho : o.val = slot.val := hslot.symm
  obtain ⟨xs, hx, -, -⟩ := h.output
  obtain ⟨q', hrestart, hq'⟩ := restart_spec st slot hslotL hpe o ho xs hx
  let p1 : Pending S A := restartRow st.now p
  let st1 : Dns B L S A C Q P X := withRow { st with output := q' } slot p1
  have hpe1 : st1.lookups.rows.val[slot.val]'(by rw [array_length]; exact hslotL) = p1 := by
    simp [st1, withRow, Array.set_val_eq]
  let st2 : Dns B L S A C Q P X := withRow st1 slot (f p1)
  have hpe2 : st2.lookups.rows.val[slot.val]'(by rw [array_length]; exact hslotL) = f p1 := by
    simp [st2, withRow, Array.set_val_eq]
  obtain ⟨hfq, hfc, hfr, hfa⟩ := hf p1
  have hp1r : p1.remaining = p.remaining := rfl
  obtain ⟨r', c', hrun, hr', hc'⟩ := spend_spec st2 slot hslotL hpe2 (by
    rw [hfr, hp1r]; unfold DnsEngine.pendingCredits at hpc; exact hpc)
  have hr2 : r'.val = p.remaining.val - 1 := by rw [hr', hfr]; rfl
  have hc2 : c'.val + (2 * p.remaining.val + 1) = st.client_credits.val + (2 * r'.val + 1) := by
    have := hc'; rw [hfr] at this; exact this
  let p2 : Pending S A := { f p1 with remaining := r' }
  have hatt1 : p1.attempt_count.val ≤ p1.sent_count.val := by simp [p1, restartRow]
  have hrow1 : RowOk cfg p1 := { hrow with attempts := hatt1, work := hrow.work }
  have hrowf := hfrow p1 hrow1 rfl
  have hwork2 : p2.sent_count.val + p2.remaining.val ≤ cfg.workLimit := by
    have := hrowf.work
    have hr0 : (f p1).remaining.val = p.remaining.val := by rw [hfr]; rfl
    simp only [p2]; omega
  have hrow2 : RowOk cfg p2 := { hrowf with work := hwork2 }
  have hrel := rel_clear_row h at' hat slot hslot hp p2 (by show (f p1).request = p.request; rw [hfq]; rfl)
    (by show (f p1).current = p.current; rw [hfc]; rfl)
    (by show (f p1).attempt_count.val = 0; rw [hfa]; rfl) hrow2 c'
    (by simp only [DnsEngine.pendingCredits, pendView, p2]; omega) o ho q'
    (fun ys hys => by rw [QueueProofs.holds_unique st.output ys xs hys hx]; exact hq')
  refine ⟨r', _, ?_, hr2, hrel⟩
  rw [hcall st hslotL, hrestart]
  simp only [bind_ok]
  rw [show withRow { st with output := q' } slot (restartRow st.now p) = st1 from rfl]
  rw [show st1.lookups.rows.val[slot.val]'(by rw [array_length]; exact hslotL) = p1 from hpe1]
  rw [show withRow st1 slot (f p1) = st2 from rfl, hrun]
  simp only [st2, st1, withRow, set_set_same, p2]

/-- `retry::Dns::retry_classic` on the live lookup at position `at` (slot
`slot`) is the spec's `retryClassic` of it. -/
theorem retry_classic_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p) :
    ∃ st', retry.Dns.retry_classic st slot = ok st' ∧
      Rel cfg st' (DnsEngine.retryClassic s (pendView p)) := by
  let f : Pending S A → Pending S A := fun x =>
    { x with round_count := 0#usize, edns := false, preferred := none }
  obtain ⟨hslotL, -, -, hlen, hsp⟩ := row_at h at' hat slot hslot hp
  obtain ⟨r', st', hrun, hr', hrel⟩ := retry_with h at' hat slot hslot hp f
    (fun x => ⟨rfl, rfl, rfl, rfl⟩)
    (fun x hx _ => { hx.noRound with preferredIndex := by simp [f] })
    retry.Dns.retry_classic
    (fun st1 hs => by
      simp [retry.Dns.retry_classic, Array.index_mut_usize, index_ok _ _ hs, withRow, f])
  refine ⟨st', hrun, ?_⟩
  have hview : pendView { f (restartRow st.now p) with remaining := r' } =
      classicRow s.now (pendView p) := by
    simp only [f, classicRow, restartRow, pendView, h.now, hr']
    simp [currentView]
  rw [hview] at hrel
  have hmap := map_handle_set s.lookups at'.val hlen h.handles (classicRow s.now (pendView p))
  rw [hsp] at hmap
  rw [retryClassic_eq, hmap]
  exact hrel

/-- `retry::Dns::retry_tcp` on the live lookup at position `at` (slot
`slot`) and its server `server` is the spec's `retryTcp` of it at that
server. -/
theorem retry_tcp_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (server : Usize) (hserver : server.val < serverCount p) :
    ∃ st', retry.Dns.retry_tcp st slot server = ok st' ∧
      Rel cfg st' (DnsEngine.retryTcp s (pendView p) (epView (serverRow p server.val))) := by
  have hS := h.capS
  have hsc := serverCount_le p
  have h8 : server.val < 256 := by omega
  let j : U8 := UScalar.cast .U8 server
  have hj : j.val = server.val := cast_usize_u8 server h8
  let f : Pending S A → Pending S A := fun x => { x with tcp := true, preferred := some j }
  have hpref : ∀ x : Pending S A, x.request = p.request →
      ∀ k, (f x).preferred = some k → k.val < (lookupView (f x).request).servers.length := by
    intro x hreq k hk
    simp only [f, Option.some.injEq] at hk
    subst hk
    have := serversView_length p
    simp only [serversView] at this
    simp only [f, hreq]
    omega
  obtain ⟨hslotL, -, -, hlen, hsp⟩ := row_at h at' hat slot hslot hp
  obtain ⟨r', st', hrun, hr', hrel⟩ := retry_with h at' hat slot hslot hp f
    (fun x => ⟨rfl, rfl, rfl, rfl⟩)
    (fun x hx hreq => { hx with preferredIndex := hpref x hreq })
    (fun st1 sl => retry.Dns.retry_tcp st1 sl server)
    (fun st1 hs => by
      simp [retry.Dns.retry_tcp, Array.index_mut_usize, index_ok _ _ hs, lift, withRow, f, j])
  refine ⟨st', hrun, ?_⟩
  have hsv : serverAt (lookupView p.request).servers j = epView (serverRow p server.val) := by
    have hi : server.val < (serversView p).length := by rw [serversView_length]; exact hserver
    rw [← serversView_get p server.val hi]
    simp [serverAt, serversView, List.getD_eq_getElem?_getD, hj, List.getElem?_eq_getElem hi]
  have hview : pendView { f (restartRow st.now p) with remaining := r' } =
      tcpRow s.now (pendView p) (epView (serverRow p server.val)) := by
    simp only [f, tcpRow, restartRow, pendView, h.now, hr', Option.map_some, hsv]
    simp [currentView]
  rw [hview] at hrel
  have hmap := map_handle_set s.lookups at'.val hlen h.handles
    (tcpRow s.now (pendView p) (epView (serverRow p server.val)))
  rw [hsp] at hmap
  rw [retryTcp_eq, hmap]
  exact hrel

end DnsEngineRust

#print axioms DnsEngineRust.restart_spec
#print axioms DnsEngineRust.retry_with
#print axioms DnsEngineRust.retry_classic_spec
#print axioms DnsEngineRust.retry_tcp_spec
