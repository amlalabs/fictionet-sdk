import FictionetEngineDns
import Dns.Spec.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lookup.Eligible
import DnsEngine.Effect.Lookup.FirstNext
import DnsEngine.Effect.Lookup.AllInRound
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Record.Notation
import DnsEngine.Effect.Lib.RouteSame
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Rtt.SoleSend
import DnsEngine.Effect.Rtt.Tally

/-! # Which server a lookup sends to next, and which send it samples, against `rfc/dns`

* `first_next_rfc`: the server `lookup::first_next` picks meets
  `Dns.Resolver.NextAddressRecommended` (RFC 1035 7.2): it is in the live
  eligible server list, and not yet tried in this round unless every eligible
  server was.
* `sole_send_rtt_rfc`: `rtt::sole_send` gives an RTT sample `now - sent` only
  when exactly one transmission is on the route, never from an ambiguous
  retransmission (`Dns.Resolver.RttSampleOk`, RFC 1035 7.3). The scan is read
  through `DnsEffect.Rtt.SoleSendScan`.

The two stay in one file, in this order: `sole_send_rtt_rfc`'s statement is
elaborated with the case split on `Option` that `first_next_rfc`'s statement
makes, and the pin of `sole_send_rtt_rfc` records that. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsEngineRetry

variable {S A : Std.Usize}

/-- RFC 1035 7.2: when `lookup::first_next` selects a server (with no TCP
preference and `all_in` from `lookup::all_in_round`), that server's endpoint
meets `Dns.Resolver.NextAddressRecommended`: it is in the eligible server list
and has not been tried in this round unless every eligible server has been tried. -/
theorem first_next_rfc (p : Pending S A) (retry : Std.U32)
    (all_in : Bool) (srv : Std.Usize)
    (hpref : p.preferred = none)
    (hrc : p.round_count.val ≤ S.val)
    (hdistinct : ∀ i j (hi : i < S.val) (hj : j < S.val),
      i < min p.request.server_count.val S.val →
      j < min p.request.server_count.val S.val →
      epOf(p.request.servers.val[i]'(by rw [p.request.servers.property]; exact hi)) =
      epOf(p.request.servers.val[j]'(by rw [p.request.servers.property]; exact hj)) → i = j)
    (hround_lt : ∀ j (hj : j < S.val), j < p.round_count.val →
      (p.round.val[j]'(by rw [p.round.property]; exact hj)).val < min p.request.server_count.val S.val)
    (hall : lookup.all_in_round p retry = ok all_in)
    (hfirst : lookup.first_next p retry all_in = ok srv)
    (hlt : srv.val < min p.request.server_count.val S.val) :
    Dns.Resolver.NextAddressRecommended
      (((List.range (min p.request.server_count.val S.val)).filter
          (fun i => if hi : i < S.val then
              match Option.ofResult (lookup.eligible p (UScalar.ofNatCore i (by
                have := S.hBounds; omega) : Std.Usize) retry) with
              | some true => true | _ => false
            else false)).map
          (fun i => match p.request.servers.val[i]? with | some e => epOf(e) | none => epOf(Endpoint.ZERO)))
      ((p.round.val.take p.round_count.val).map
          (fun idx : Std.U8 => match p.request.servers.val[idx.val]? with | some e => epOf(e) | none => epOf(Endpoint.ZERO)))
      (match p.request.servers.val[srv.val]? with | some e => epOf(e) | none => epOf(Endpoint.ZERO)) := by
  have hcv := DnsEffect.Lookup.serverCount_val p.request
  have hsv : srv.val = DnsEffect.Lookup.firstNext p retry all_in :=
    (DnsEffect.Lookup.first_next_effect _ _ _ _).mp hfirst
  have his : DnsEffect.Lookup.isNextAt p srv.val retry all_in = true := by
    rw [hsv]; exact DnsEffect.Lookup.firstNext_isNext _ _ _ (by rw [← hsv]; omega)
  simp only [DnsEffect.Lookup.isNextAt, hpref, Bool.and_eq_true] at his
  obtain ⟨hel_b, his⟩ := his
  have hel : lookup.eligible p srv retry = ok true := by
    rw [DnsEffect.Lookup.eligible_eq, hel_b]
  have hin_mem : ∀ (i : Nat) (hi : i < min p.request.server_count.val S.val),
      (match p.request.servers.val[i]? with | some e => epOf(e) | none => epOf(Endpoint.ZERO)) ∈
        (p.round.val.take p.round_count.val).map
          (fun idx : Std.U8 => match p.request.servers.val[idx.val]? with | some e => epOf(e) | none => epOf(Endpoint.ZERO)) ↔
      DnsEffect.Lookup.inRound p i = true := by
    intro i hi
    have hiS : i < S.val := by omega
    rw [DnsEffect.Lookup.inRound_iff]
    constructor
    · intro hmem
      obtain ⟨idx, hidx_mem, hidx_eq⟩ := List.mem_map.mp hmem
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hidx_mem
      simp only [List.length_take, p.round.property] at hj
      have hjrc : j < p.round_count.val := by omega
      have hjS : j < S.val := by omega
      simp only [List.getElem_take] at hj_eq
      have hidx_lt : idx.val < min p.request.server_count.val S.val := by
        rw [← hj_eq]; exact hround_lt j hjS hjrc
      have hidxS : idx.val < S.val := by omega
      rw [List.getElem?_eq_getElem (by rw [p.request.servers.property]; exact hidxS),
        List.getElem?_eq_getElem (by rw [p.request.servers.property]; exact hiS)] at hidx_eq
      have heq_i := hdistinct idx.val i hidxS hiS hidx_lt hi hidx_eq
      have hl : j < p.round.val.length := by rw [p.round.property]; exact hjS
      have hgetD : p.round.val.getD j 0#u8 = p.round.val[j]'hl := by
        simp [List.getD, List.getElem?_eq_getElem hl]
      refine ⟨j, hjrc, ?_⟩
      unfold DnsEffect.Lookup.roundHit
      rw [decide_eq_true_iff]
      exact ⟨hjS, by rw [hgetD, hj_eq]; exact heq_i⟩
    · rintro ⟨j, hjrc, hhit⟩
      unfold DnsEffect.Lookup.roundHit at hhit
      rw [decide_eq_true_iff] at hhit
      obtain ⟨hjS, hjeq⟩ := hhit
      have hl : j < p.round.val.length := by rw [p.round.property]; exact hjS
      have hgetD : p.round.val.getD j 0#u8 = p.round.val[j]'hl := by
        simp [List.getD, List.getElem?_eq_getElem hl]
      rw [hgetD] at hjeq
      rw [List.mem_map]
      refine ⟨p.round.val[j]'hl, ?_, ?_⟩
      · rw [List.mem_iff_getElem]
        exact ⟨j, by simp [List.length_take, p.round.property]; omega, by simp [List.getElem_take]⟩
      · rw [hjeq]
  have hsrv_eq : UScalar.ofNatCore srv.val (by have := S.hBounds; omega) = srv :=
    UScalar.eq_of_val_eq rfl
  have hsrvS : srv.val < S.val := by omega
  constructor
  · rw [List.mem_map]
    refine ⟨srv.val, ?_, rfl⟩
    rw [List.mem_filter, List.mem_range]
    exact ⟨hlt, by simp [hsrvS, hsrv_eq, hel, Option.ofResult]⟩
  · cases all_in with
    | false =>
      left
      intro hm
      have ht := (hin_mem srv.val hlt).mp hm
      rw [ht] at his
      exact absurd his (by decide)
    | true =>
      right
      have hallb : DnsEffect.Lookup.allInRound p retry = true :=
        DnsEffect.Lib.ok_inj ((DnsEffect.Lookup.all_in_round_eq p retry).symm.trans hall)
      rw [DnsEffect.Lookup.allInRound_iff] at hallb
      intro ep hep
      rw [List.mem_map] at hep
      obtain ⟨i, hi_f, rfl⟩ := hep
      rw [List.mem_filter, List.mem_range] at hi_f
      obtain ⟨hi_lt, hi_el⟩ := hi_f
      have hiS : i < S.val := by omega
      set iU : Std.Usize := UScalar.ofNatCore i (by have := S.hBounds; omega)
      have hel_i : lookup.eligible p iU retry = ok true := by
        simp only [hiS, ↓reduceDIte] at hi_el
        cases h : lookup.eligible p iU retry with
        | ret b =>
          rw [h] at hi_el
          cases b with
          | true => rfl
          | false => simp [Option.ofResult] at hi_el
        | vis _ _ => rw [h] at hi_el; simp [Option.ofResult] at hi_el
        | div => rw [h] at hi_el; simp [Option.ofResult] at hi_el
      have helb : DnsEffect.Lookup.eligibleAt p i retry = true :=
        DnsEffect.Lib.ok_inj ((DnsEffect.Lookup.eligible_eq p iU retry).symm.trans hel_i)
      have hdone := hallb i (by omega)
      unfold DnsEffect.Lookup.doneInRound at hdone
      rw [helb] at hdone
      have hin : DnsEffect.Lookup.inRound p i = true := by simpa using hdone
      exact (hin_mem i hi_lt).mpr hin

/-- Transmission `j`, sent at `sent`, is the only one on `route` among the
first `at_` of the row. -/
private structure SoleBefore (p : Pending S A) (route : Route) (at_ : Nat) (sent : Std.U64)
    (j : Nat) : Prop where
  inA : j < A.val
  before : j < at_
  same : Route.same (p.attempts.val[j]'(by rw [p.attempts.property]; exact inA)).route route = ok true
  sent_eq : (p.attempts.val[j]'(by rw [p.attempts.property]; exact inA)).sent = sent
  unique : ∀ j' (hj' : j' < A.val), j' < at_ →
    Route.same (p.attempts.val[j']'(by rw [p.attempts.property]; exact hj')).route route = ok true →
      j' = j

private theorem sole_send_scan (p : Pending S A) (route : Route)
    (hac : p.attempt_count.val ≤ A.val) :
    ∀ (k : Nat) (at_ found : Std.Usize) (sent : Std.U64),
      at_.val + k = p.attempt_count.val →
      found.val ≤ at_.val →
      (found.val = 1 → ∃ j, SoleBefore p route at_.val sent j) →
      (found.val = 0 → ∀ j (hj : j < A.val), j < at_.val →
        Route.same (p.attempts.val[j]'(by rw [p.attempts.property]; exact hj)).route route = ok false) →
      ∃ res, DnsEffect.Rtt.SoleSendScan p route found sent at_ res ∧
        (res.1.val = 1 →
          ((p.attempts.val.take p.attempt_count.val).filter
            (fun a => match Option.ofResult (Route.same a.route route) with
              | some true => true | _ => false)).map
              (fun a => a.sent.val) = [res.2.val]) := by
  intro k
  induction k with
  | zero =>
    intro at_ found sent hk hle h1 h0
    have hge : ¬ (at_ < p.attempt_count) := by scalar_tac
    refine ⟨(found, sent), .done hge, ?_⟩
    intro hf1
    obtain ⟨j, sb⟩ := h1 hf1
    have hj := sb.before; have hsame := sb.same; have hjsent := sb.sent_eq
    have huniq := sb.unique
    have hfilt : ∀ (l : List Attempt) (off : Nat),
        (∀ m (hm : m < l.length) (hmo : off + m < A.val),
          l[m]'hm = p.attempts.val[off + m]'(by rw [p.attempts.property]; exact hmo)) →
        off + l.length = at_.val →
        (l.filter (fun a => match Option.ofResult (Route.same a.route route) with
          | some true => true | _ => false)).map
          (fun a => a.sent.val) =
        if off ≤ j then [sent.val] else [] := by
      intro l
      induction l with
      | nil =>
        intro off _ hoff
        simp at hoff
        have : ¬ (off ≤ j) := by omega
        simp [this]
      | cons hd tl ihtl =>
        intro off hget hoff
        have hoffA : off < A.val := by simp at hoff; omega
        have hhd : hd = p.attempts.val[off]'(by rw [p.attempts.property]; exact hoffA) := by
          have := hget 0 (by simp) hoffA; simpa using this
        have htl := ihtl (off + 1) (fun m hm hmo => by
          have := hget (m + 1) (by simp; omega) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 m] using this) (by simp at hoff; omega)
        by_cases hoj : off = j
        · subst hoj
          have hofT : Option.ofResult (ok true) = some true := rfl
          rw [List.filter_cons, hhd, hsame, hofT]
          simp only [↓reduceIte, List.map_cons, htl, show ¬ (off + 1 ≤ off) by omega,
            le_refl, hjsent]
        · obtain ⟨b, hb⟩ : ∃ b, Route.same hd.route route = ok b :=
            ⟨_, DnsEffect.Lib.route_same_eq hd.route route⟩
          have hbF : b = false := by
            cases b with
            | false => rfl
            | true =>
              rw [hhd] at hb
              exact absurd (huniq off hoffA (by simp at hoff; omega) hb) hoj
          subst hbF
          have hofF : Option.ofResult (ok false) = some false := rfl
          rw [List.filter_cons, hb, hofF]
          simp only [Bool.false_eq_true, ↓reduceIte, htl]
          by_cases hle' : off ≤ j
          · simp [hle', show off + 1 ≤ j by omega]
          · simp [hle', show ¬ (off + 1 ≤ j) by omega]
    have hmain := hfilt (p.attempts.val.take p.attempt_count.val) 0
      (fun m hm hmo => by simp [List.getElem_take])
      (by simp [List.length_take, p.attempts.property]; omega)
    simpa [Nat.zero_le] using hmain
  | succ k ih =>
    intro at_ found sent hk hle h1 h0
    have hlt : at_ < p.attempt_count := by scalar_tac
    have hltAv : at_.val < A.val := by omega
    have hidx := DnsEffect.Table.index_live p.attempts at_ hltAv
    obtain ⟨bs, hbs⟩ : ∃ b, Route.same
        (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)).route route = ok b :=
      ⟨_, DnsEffect.Lib.route_same_eq _ route⟩
    obtain ⟨at1, hat1, hat1v⟩ := DnsEffect.Lib.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    cases bs with
    | false =>
      obtain ⟨res, hres, hspec⟩ := ih at1 found sent (by simp at hat1v; omega)
        (by simp at hat1v; omega)
        (fun hf1 => by
          obtain ⟨j, sb⟩ := h1 hf1
          refine ⟨j, {
            inA := sb.inA
            before := by have := sb.before; simp at hat1v; omega
            same := sb.same
            sent_eq := sb.sent_eq
            unique := fun j' hj'A hj' hs' => ?_ }⟩
          by_cases hje : j' = at_.val
          · subst hje; rw [hbs, ok.injEq] at hs'; cases hs'
          · exact sb.unique j' hj'A (by simp at hat1v; omega) hs')
        (fun hf0 j hjA hj => by
          by_cases hje : j = at_.val
          · subst hje; exact hbs
          · exact h0 hf0 j hjA (by simp at hat1v; omega))
      exact ⟨res, .next hlt hidx ((DnsEffect.Rtt.tally_effect _ _ _ _ _).mpr (.skipped hbs)) hat1 hres,
        hspec⟩
    | true =>
      obtain ⟨found1, hfound1, hfound1v⟩ := DnsEffect.Lib.ok_of_spec
        (Usize.add_spec (x := found) (y := 1#usize) (by scalar_tac))
      obtain ⟨res, hres, hspec⟩ := ih at1 found1
        (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)).sent
        (by simp at hat1v; omega)
        (by simp at hat1v hfound1v; omega)
        (fun hf1 => by
          have hf0 : found.val = 0 := by simp at hfound1v; omega
          refine ⟨at_.val, {
            inA := hltAv
            before := by simp at hat1v; omega
            same := hbs
            sent_eq := rfl
            unique := fun j' hj'A hj' hs' => ?_ }⟩
          by_cases hje : j' = at_.val
          · exact hje
          · have := h0 hf0 j' hj'A (by simp at hat1v; omega)
            rw [this, ok.injEq] at hs'; cases hs')
        (fun hf0 => by simp at hfound1v; omega)
      exact ⟨res, .next hlt hidx ((DnsEffect.Rtt.tally_effect _ _ _ _ _).mpr (.counted hbs hfound1))
        hat1 hres, hspec⟩

/-- RFC 1035 7.3: `rtt::sole_send` produces an RTT sample `now - sent` only
when there is a single transmission on `route` (never from an ambiguous
retransmission), meeting `Dns.Resolver.RttSampleOk`. -/
theorem sole_send_rtt_rfc (p : Pending S A) (route : Route)
    (now : Std.U64) (hac : p.attempt_count.val ≤ A.val) :
    ∃ opt, rtt.sole_send p route = ok opt ∧
      Dns.Resolver.RttSampleOk
        (((p.attempts.val.take p.attempt_count.val).filter
            (fun a => match Option.ofResult (Route.same a.route route) with
              | some true => true | _ => false)).map
            (fun a => a.sent.val))
        none now.val
        (opt.map fun s => now.val - s.val) := by
  obtain ⟨⟨found, sent⟩, hscan, hspec⟩ := sole_send_scan p route hac
    p.attempt_count.val 0#usize 0#usize 0#u64 (by simp) (by simp)
    (fun h => by simp at h) (fun _ j _ hj => by simp at hj)
  by_cases hf : found = 1#usize
  · subst hf
    refine ⟨some sent, (DnsEffect.Rtt.sole_send_effect _ _ _).mpr (.sole hscan), ?_⟩
    intro s hs
    simp only [Option.map_some, Option.some.injEq] at hs
    right
    exact ⟨sent.val, hspec rfl, hs.symm⟩
  · refine ⟨none, (DnsEffect.Rtt.sole_send_effect _ _ _).mpr (.notSole hscan hf), ?_⟩
    intro s hs; cases hs

end DnsEngineRetry
