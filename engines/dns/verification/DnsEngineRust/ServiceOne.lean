import DnsEngineRust.ServiceTcp

/-! # Tick, part 7: one lookup serviced

`service_one_spec`: `Dns::service_one` for the live lookup at list
position `at`, before its deadline and with work left, is one spec
`ServiceOne` step: `early` when it is not due, `exhaustedServers` when it
has no next server (`first_next_view`), and otherwise the UDP or TCP
step (`service_udp_spec`, `service_tcp_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

theorem u64_lt_val {x y : U64} (h : x < y) : x.val < y.val := by scalar_tac

theorem u64_not_lt_val {x y : U64} (h : ¬ x < y) : y.val ≤ x.val := by scalar_tac

theorem usize_ge_of_val {r n : Usize} (h : n.val ≤ r.val) : r ≥ n := by scalar_tac

theorem usize_not_ge_of_val {r n : Usize} (h : r.val < n.val) : ¬ r ≥ n := by scalar_tac

/-- `Dns::service_one` for the live lookup at list position `at`, before
its deadline and with work left: one `ServiceOne` step of the spec, from
`s` to a state related to the engine's, at the same time, within the
credit budget. Only that lookup's row changes, or it leaves the list
(`gone`). -/
theorem service_one_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (at' : Usize) (hat : at'.val < st.lookups.count.val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (hdead : s.now < (pendView p).request.deadline) (hwork : 0 < (pendView p).remaining) :
    ∃ gone st' s', tick.Dns.service_one st at' = ok (gone, st') ∧
      DnsEngine.ServiceOne cfg (pendView p) s s' ∧ Rel cfg st' s' ∧ s'.now = s.now ∧
      DnsEngine.retainedCredits s' ≤ cfg.maxRetained ∧
      (gone = true → s'.lookups = s.lookups.eraseIdx at'.val) ∧
      (gone = false → ∃ p', s'.lookups = s.lookups.set at'.val p') := by
  have hag := h.agrees
  have hplive : p ∈ live st.lookups := List.mem_of_getElem? hp
  have hok := h.rows p hplive
  have hS := h.capS
  obtain ⟨slot, hsl, hslv⟩ := slot_spec (Pending.Insts.CoreMarkerCopy S A) st.lookups h.lookupsOk
    at' hat
  obtain ⟨hslotL, hpe, hrowp, hlen, hsp⟩ := row_at h at' hat slot hslv hp
  have hnotL : ¬ slot ≥ L := by scalar_tac
  have hidx : Array.index_usize st.lookups.rows slot = ok p := by
    rw [index_ok _ _ hslotL, hpe]
  have hmem : pendView p ∈ s.lookups := by rw [← hsp]; exact List.getElem_mem hlen
  have hsame : s.lookups = s.lookups.set at'.val (pendView p) := by
    rw [← hsp, List.set_getElem_self]
  have hnext : (pendView p).next = p.next.val := rfl
  have hpre : ∀ (k : Result (Bool × Dns B L S A C Q P X)),
      (do
        let all_in ← lookup.all_in_round p st.config.retry_limit
        let first ← lookup.first_next p st.config.retry_limit all_in
        let i ← lookup.server_count p.request
        if first >= i then do
          let self1 ← tick.Dns.finish st at' Failure.NoServers
          ok (true, self1)
        else
          if p.tcp then tick.Dns.service_tcp st at' slot all_in
          else tick.Dns.service_udp st at' slot all_in) = k →
      ¬ st.now < p.next → tick.Dns.service_one st at' = k := by
    intro k hk hnot
    rw [tick.Dns.service_one]
    simp only [hsl, bind_ok, hnotL, ↓reduceIte, hidx, hnot]
    exact hk
  by_cases hearly : st.now < p.next
  · -- Not due yet.
    refine ⟨false, st, s, ?_, ?_, h, rfl, bound, (fun hf => by cases hf),
      fun _ => ⟨pendView p, hsame⟩⟩
    · rw [tick.Dns.service_one]
      simp only [hsl, bind_ok, hnotL, ↓reduceIte, hidx, hearly]
    · exact DnsEngine.ServiceOne.early s hmem (by rw [h.now, hnext]; exact u64_lt_val hearly)
  · have hdue : (pendView p).next ≤ s.now := by
      rw [h.now, hnext]; exact u64_not_lt_val hearly
    have hall := all_in_round_spec hag hok hS
    obtain ⟨r, hr, hle, hiff, _⟩ := first_next_view hag hok hS
    obtain ⟨n, hn, hnv⟩ := server_count_spec p.request
    have hnc : n.val = serverCount p := by simp [serverCount, hnv]
    by_cases hge : serverCount p ≤ r.val
    · -- No next server.
      have hge' : r ≥ n := usize_ge_of_val (by omega)
      obtain ⟨p0, st', hp0, hfin, hrel, hlive', hret⟩ := finish_spec h bound at' hat .NoServers
      rw [hp] at hp0
      cases hp0
      refine ⟨true, st', _, ?_, ?_, hrel, finish_now _ _ _, le_trans hret bound, ?_,
        (fun hf => by cases hf)⟩
      · apply hpre _ _ hearly
        simp only [hall, bind_ok, hr, hn, hge', ↓reduceIte, hfin]
      · exact DnsEngine.ServiceOne.exhaustedServers s hmem hdue
          (fun he => by have := hiff.mpr he; omega)
      · intro _
        rw [hrel.lookups, hlive', map_eraseIdx, ← h.lookups]
    · have hlt : ¬ r ≥ n := usize_not_ge_of_val (by omega)
      cases htcp : p.tcp with
      | false =>
        obtain ⟨gone, st', s', hrun, hstep, hrel, hnow, hret, hgone, hstay⟩ :=
          service_udp_spec h bound at' hat slot hslv hp hdead hdue hwork htcp
        refine ⟨gone, st', s', ?_, hstep, hrel, hnow, hret, hgone, hstay⟩
        apply hpre _ _ hearly
        simp only [hall, bind_ok, hr, hn, hlt, ↓reduceIte, htcp, Bool.false_eq_true, hrun]
      | true =>
        obtain ⟨gone, st', s', hrun, hstep, hrel, hnow, hret, hgone, hstay⟩ :=
          service_tcp_spec h bound at' hat slot hslv hp hdead hdue hwork htcp
        refine ⟨gone, st', s', ?_, hstep, hrel, hnow, hret, hgone, hstay⟩
        apply hpre _ _ hearly
        simp only [hall, bind_ok, hr, hn, hlt, ↓reduceIte, htcp, hrun]

/-! ## What `advance` leaves (spec side) -/

/-- Finishing lookups one after another keeps the lookups with none of
their handles. -/
theorem foldl_finish_lookups (g : DnsEngine.State → DnsEngine.Pending → DnsEngine.Result) :
    ∀ (es : List DnsEngine.Pending) (acc : DnsEngine.State),
      (es.foldl (fun acc p => DnsEngine.finish acc p (g acc p)) acc).lookups =
        acc.lookups.filter (fun x => es.all fun p => x.request.handle != p.request.handle)
  | [], acc => by simp
  | p :: es, acc => by
    rw [List.foldl_cons, foldl_finish_lookups g es]
    simp only [DnsEngine.finish, DnsEngine.clearQueries, DnsEngine.enqueue, List.filter_filter,
      List.all_cons]
    congr 1
    funext x
    rw [Bool.and_comm]

/-- After `advance`, every lookup is before its deadline and has work
left: the spec finishes every other one. `Service` then services each
of them (`service_spec`'s premise). -/
theorem advance_live (cfg : DnsEngine.Config) (s : DnsEngine.State) (elapsed : Nat) :
    ∀ q ∈ (DnsEngine.advance cfg s elapsed).lookups,
      (DnsEngine.advance cfg s elapsed).now < q.request.deadline ∧ 0 < q.remaining := by
  intro q hq
  have hnow : (DnsEngine.advance cfg s elapsed).now = s.now + elapsed := by
    simp only [DnsEngine.advance, DnsEngine.expireAsked]
    exact foldl_finishOne_now _ _
  rw [hnow]
  simp only [DnsEngine.advance, DnsEngine.expireAsked] at hq
  rw [foldl_finish_lookups] at hq
  obtain ⟨hmem, hall⟩ := List.mem_filter.mp hq
  have hnot : ¬ (decide (q.request.deadline ≤ s.now + elapsed) || q.remaining == 0) = true := by
    intro hexp
    have hqe : q ∈ s.lookups.filter (fun p =>
        decide (p.request.deadline ≤ s.now + elapsed) || p.remaining == 0) :=
      List.mem_filter.mpr ⟨hmem, hexp⟩
    have := List.all_eq_true.mp hall q hqe
    simp at this
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hnot
  omega

/-! ## The pass over the lookups -/

theorem usize_lt_of_val {x y : Usize} (h : x.val < y.val) : x < y := by scalar_tac

theorem usize_not_lt_of_val {x y : Usize} (h : y.val ≤ x.val) : ¬ x < y := by scalar_tac

/-- The engine fields `service`'s loop hands back. -/
def loopOut (st : Dns B L S A C Q P X) :=
  (st.now, st.connection_count, st.opening_count, st.client_credits, st.draw, st.server_idle,
    st.output, st.asked, st.next_handle, st.config, st.lookups.rows, st.lookups.order,
    st.lookups.count, st.rtts,
    st.connections, st.opening)

/-- `service`'s loop from list position `at`: the spec services the rows
from `at` on, in order (`Service`). A row that finishes leaves the list,
so the loop stays at `at`; any other row is rewritten in place, so the
loop moves on. Rows not yet reached are never changed, so the rows still
to do are the tail of the list. -/
theorem service_loop_spec : ∀ (n : Nat) (st : Dns B L S A C Q P X) (s : DnsEngine.State)
    (at' : Usize), st.lookups.count.val - at'.val = n → Rel cfg st s →
    DnsEngine.retainedCredits s ≤ cfg.maxRetained → at'.val ≤ st.lookups.count.val →
    (∀ q ∈ s.lookups.drop at'.val, s.now < q.request.deadline ∧ 0 < q.remaining) →
    ∃ st' s', tick.Dns.service_loop st at' = ok (loopOut st') ∧
      DnsEngine.Service cfg (s.lookups.drop at'.val) s s' ∧ Rel cfg st' s' ∧ s'.now = s.now ∧
      DnsEngine.retainedCredits s' ≤ cfg.maxRetained := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro st s at' hn h bound hle hlive
  have hlen := h.lookups_length
  by_cases hlt : at'.val < st.lookups.count.val
  · have hat'' : at' < st.lookups.count := usize_lt_of_val hlt
    have hl : at'.val < (live st.lookups).length := by rw [h.lookupsOk.live_length]; exact hlt
    have hp : (live st.lookups)[at'.val]? = some ((live st.lookups)[at'.val]'hl) :=
      List.getElem?_eq_getElem hl
    generalize (live st.lookups)[at'.val]'hl = p at hp
    have hl' : at'.val < s.lookups.length := by rw [← hlen]; exact hlt
    have hsl : s.lookups.drop at'.val = pendView p :: s.lookups.drop (at'.val + 1) := by
      rw [List.drop_eq_getElem_cons hl']
      congr 1
      have : s.lookups[at'.val]? = some (pendView p) := by
        rw [h.lookups, List.getElem?_map, hp]; rfl
      rw [List.getElem?_eq_getElem hl'] at this
      exact Option.some.inj this
    have hP := hlive (pendView p) (by rw [hsl]; exact List.mem_cons_self)
    have hrest : ∀ q ∈ s.lookups.drop (at'.val + 1),
        s.now < q.request.deadline ∧ 0 < q.remaining :=
      fun q hq => hlive q (by rw [hsl]; exact List.mem_cons_of_mem _ hq)
    obtain ⟨gone, st1, s1, hrun, hstep, h1, hnow, hret, hgone, hstay⟩ :=
      service_one_spec h bound at' hlt hp hP.1 hP.2
    cases gone with
    | true =>
      have hs1 := hgone rfl
      have hc1 : st1.lookups.count.val + 1 = st.lookups.count.val := by
        rw [h1.lookups_length, hs1, List.length_eraseIdx_of_lt hl', hlen]; omega
      have hdrop1 : s1.lookups.drop at'.val = s.lookups.drop (at'.val + 1) := by
        rw [hs1]; exact drop_eraseIdx_self _ _ hl'
      obtain ⟨st', s', hrun', hserv, hrel, hnow', hret'⟩ :=
        ih (st1.lookups.count.val - at'.val) (by omega) st1 s1 at' rfl h1 hret (by omega)
          (by rw [hdrop1, hnow]; exact hrest)
      refine ⟨st', s', ?_, ?_, hrel, by rw [hnow', hnow], hret'⟩
      · rw [tick.Dns.service_loop]
        simp only [hat'', ↓reduceIte, hrun, bind_ok]
        exact hrun'
      · rw [hsl]
        exact DnsEngine.Service.cons _ _ s s1 s' hstep (by rw [← hdrop1]; exact hserv)
    | false =>
      obtain ⟨p', hs1⟩ := hstay rfl
      obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (succ_le_max _ _ hlt)
      have hc1 : st1.lookups.count.val = st.lookups.count.val := by
        rw [h1.lookups_length, hs1, List.length_set, hlen]
      have hdrop1 : s1.lookups.drop at1.val = s.lookups.drop (at'.val + 1) := by
        rw [hs1, hv]; exact List.drop_set_of_lt (Nat.lt_succ_self _)
      obtain ⟨st', s', hrun', hserv, hrel, hnow', hret'⟩ :=
        ih (st1.lookups.count.val - at1.val) (by omega) st1 s1 at1 rfl h1 hret (by omega)
          (by rw [hdrop1, hnow]; exact hrest)
      refine ⟨st', s', ?_, ?_, hrel, by rw [hnow', hnow], hret'⟩
      · rw [tick.Dns.service_loop]
        simp only [hat'', ↓reduceIte, hrun, bind_ok, Bool.false_eq_true, hadd]
        exact hrun'
      · rw [hsl]
        exact DnsEngine.Service.cons _ _ s s1 s' hstep (by rw [← hdrop1]; exact hserv)
  · have hnot : ¬ at' < st.lookups.count := usize_not_lt_of_val (by omega)
    refine ⟨st, s, ?_, ?_, h, rfl, bound⟩
    · rw [tick.Dns.service_loop]
      simp only [hnot, ↓reduceIte]
      rfl
    · rw [List.drop_eq_nil_of_le (by rw [← hlen]; omega)]
      exact DnsEngine.Service.nil s

/-- `Dns::service`: the pass over every lookup, from a state where every
lookup is before its deadline and has work left (what `advance` leaves). -/
theorem service_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (hlive : ∀ q ∈ s.lookups, s.now < q.request.deadline ∧ 0 < q.remaining) :
    ∃ st' s', tick.Dns.service st = ok st' ∧ DnsEngine.Service cfg s.lookups s s' ∧
      Rel cfg st' s' ∧ s'.now = s.now ∧ DnsEngine.retainedCredits s' ≤ cfg.maxRetained := by
  obtain ⟨st', s', hrun, hserv, hrel, hnow, hret⟩ :=
    service_loop_spec _ st s 0#usize rfl h bound (by simp) (by simpa using hlive)
  refine ⟨st', s', ?_, by simpa using hserv, hrel, hnow, hret⟩
  rw [tick.Dns.service, hrun]
  simp only [bind_ok, loopOut]
  rfl

/-- The first half of `Transition.tick`: `Dns::advance` then
`Dns::service` reach a state related to a `mid` with
`Service cfg (advance cfg s elapsed).lookups (advance cfg s elapsed) mid`,
the first premise of the spec's tick. The clock bound is the machine
limit of owner decision 1. -/
theorem advance_service_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained) (elapsed : U64)
    (hclock : st.now.val + elapsed.val < clockLimit) :
    ∃ st1 st2 mid, tick.Dns.advance st elapsed = ok st1 ∧ tick.Dns.service st1 = ok st2 ∧
      DnsEngine.Service cfg (DnsEngine.advance cfg s elapsed.val).lookups
        (DnsEngine.advance cfg s elapsed.val) mid ∧
      Rel cfg st2 mid ∧ DnsEngine.retainedCredits mid ≤ cfg.maxRetained := by
  obtain ⟨st1, hadv, h1, bound1⟩ := advance_spec h bound elapsed hclock
  obtain ⟨st2, mid, hsvc, hserv, h2, _, bound2⟩ :=
    service_spec h1 bound1 (advance_live cfg s elapsed.val)
  exact ⟨st1, st2, mid, hadv, hsvc, hserv, h2, bound2⟩

end DnsEngineRust

#print axioms DnsEngineRust.service_one_spec
#print axioms DnsEngineRust.service_spec
#print axioms DnsEngineRust.advance_live
#print axioms DnsEngineRust.advance_service_spec
