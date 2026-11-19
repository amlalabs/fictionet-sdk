import Engine

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpOutputs

variable {P B : Type} {N M : Usize}

/-- Reading a discard count returns its exact specified value and leaves
the engine untouched. -/
theorem drops_exact (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M)
    (a : UdpSpec.State) (h : Rel bytes s a) (r : DropReason) :
    ∃ n, Udp.impl.drops ipI asRef s r = ok n ∧
      n.val = a.drops (reason r) := by
  obtain ⟨i, hi, hiv⟩ := index_spec r
  have hl : i.val < s.drops.val.length := by
    rw [s.drops.property, hiv]; exact slot_lt _
  obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (Array.index_usize_spec s.drops i hl)
  refine ⟨n, by simp [Udp.impl.drops, hi, hn], ?_⟩
  rw [hnv]
  have hv := h.drops (reason r)
  simpa [← hiv, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl] using hv

/-- The exact specified count is already within the public counter width. -/
theorem drops_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M)
    (a : UdpSpec.State) (h : Rel bytes s a) (r : DropReason) :
    ∃ n, Udp.impl.drops ipI asRef s r = ok n ∧
      n.val = a.drops (reason r) % 2 ^ 64 := by
  obtain ⟨n, hn, he⟩ := drops_exact bytes ipI asRef s a h r
  refine ⟨n, hn, ?_⟩
  have hlt : n.val < 2 ^ 64 := U64.lt_succ_max n
  rw [← he, Nat.mod_eq_of_lt hlt]

/-- Draining an answer preserves the full state relation. -/
theorem answer_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M)
    (a : UdpSpec.State) (h : Rel bytes s a) :
    ∃ o s', Udp.impl.answer ipI asRef s = ok (o, s') ∧
      o.map answerOf = (UdpSpec.answerOutput a).1 ∧
      Rel bytes s' (UdpSpec.answerOutput a).2 ∧ s'.ip = s.ip := by
  refine ⟨s.answer, { s with answer := none }, answer_next_spec ipI asRef s, h.answer, ?_, rfl⟩
  obtain ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, _, hip, hd, hrc, hrw⟩ := h
  exact ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, rfl, hip, hd, hrc, hrw⟩

/-- Draining IP preserves the binding queues, settings and counters as
well as the waiting outputs and their turn. -/
theorem ip_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M)
    (a : UdpSpec.State) (h : Rel bytes s a) :
    ∃ o s', Udp.Insts.Fictionet_coreSourceDownIpOutput.next ipI asRef s = ok (o, s') ∧
      o.map (ipOutput bytes) = (UdpSpec.ipOutput a).1 ∧
      Rel bytes s' (UdpSpec.ipOutput a).2 ∧ s'.ip = s.ip := by
  obtain ⟨o, s', hs, ho, hip, he⟩ := ip_next_refines ipI asRef bytes s a h.ip
  refine ⟨o, s', hs, ho, ?_, by rw [he]⟩
  have ha : (UdpSpec.ipOutput a).2 =
      { a with
        pending := (UdpSpec.ipOutput a).2.pending
        report := (UdpSpec.ipOutput a).2.report
        ipTurn := (UdpSpec.ipOutput a).2.ipTurn } := by
    cases hp : a.pending <;> cases hr : a.report <;> cases ht : a.ipTurn <;>
      simp [UdpSpec.ipOutput, hp, hr, ht]
    all_goals rw [← hp, ← hr, ← ht]
  obtain ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, hans, _, hd, hrc, hrw⟩ := h
  rw [he, ha]
  exact ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, hans, hip, hd, hrc, hrw⟩

/-- A missing port either stores an allowed ICMP report or counts the
specified drop. Broadcast, multicast and IP's refusal all suppress it. -/
theorem unreachable_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (s : Udp P B N M)
    (a : UdpSpec.State) (h : Rel bytes s a) (p : Datagram B) :
    ∃ s', Udp.unreachable ipI asRef s p = ok s' ∧
      Rel bytes s' (UdpSpec.unreachable a (datagram bytes p)) ∧ s'.ip = s.ip := by
  have hno := h.drop bytes ipI asRef .NoPort
  have hwait := h.drop bytes ipI asRef .ReportWaiting
  have hstore : Rel bytes { s with report := some p }
      { a with report := some (datagram bytes p) } := by
    obtain ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, hans,
      ⟨hp, _, ht⟩, hd, hrc, hrw⟩ := h
    exact ⟨hb, hn, hr, hu, hc, hbuf, hf, hw, hlo, hhi, hrep, hch, hans,
      ⟨hp, rfl, ht⟩, hd, hrc, hrw⟩
  have hr : a.report.isNone = s.report.isNone := by rw [← h.ip.2.1]; simp
  unfold Udp.unreachable UdpSpec.unreachable
  simp only [is_group_spec, bind_ok, h.report, datagram,
    UdpSpec.broadcastOrMulticast, hr]
  cases hcfg : s.config.report_unreachable <;> cases hreply : p.reply_allowed <;>
    cases hgroup : UdpSpec.groupDestination (addr p.destination) <;>
    cases hdir : p.directed_broadcast <;> cases hreport : s.report <;>
    simp only [Bool.not_true, Bool.false_eq_true,
      Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, ↓reduceIte,
      core.option.Option.is_some, Option.isSome_none, Option.isSome_some,
      Option.isNone_none, Option.isNone_some]
  all_goals simp only [h.report, hcfg, datagram, hreply, hdir] at hstore
  all_goals first | exact hno | exact hwait | exact ⟨_, rfl, hstore, rfl⟩

#print axioms drops_exact
#print axioms drops_refines
#print axioms answer_refines
#print axioms ip_refines
#print axioms unreachable_refines

end UdpOutputs
