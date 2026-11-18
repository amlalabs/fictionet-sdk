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

namespace DnsEngineRust

variable {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

theorem u64_lt_val {x y : U64} (h : x < y) : x.val < y.val := by scalar_tac

theorem u64_not_lt_val {x y : U64} (h : ¬ x < y) : y.val ≤ x.val := by scalar_tac

theorem usize_ge_of_val {r n : Usize} (h : n.val ≤ r.val) : r ≥ n := by scalar_tac

theorem usize_not_ge_of_val {r n : Usize} (h : r.val < n.val) : ¬ r ≥ n := by scalar_tac

/-- `Dns::service_one` for the live lookup at list position `at`, before
its deadline and with work left: one `ServiceOne` step of the spec, from
`s` to a state related to the engine's, at the same time, within the
credit budget. Only that lookup's row changes, or it leaves the list
(`gone`). -/
theorem service_one_spec {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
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
  have hpre : ∀ (k : Result (Bool × Dns L S A C Q P X)),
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

end DnsEngineRust

#print axioms DnsEngineRust.service_one_spec
