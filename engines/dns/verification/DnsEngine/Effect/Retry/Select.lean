import FictionetEngineDns
import DnsEngine.Effect.Config
import DnsEngine.Effect.Names
import Dns.Witnesses.Fixtures
import Dns.Spec.Resolver
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.EndpointSame
import DnsEngine.Effect.Lib.RouteSame
import DnsEngine.Effect.Lookup.Valid
import DnsEngine.Effect.Lookup.FirstNext
import DnsEngine.Effect.Lookup.AllInRound
import DnsEngine.Effect.Rtt.SoleSend
import DnsEngine.Effect.Rtt.Tally
import DnsEngine.Effect.Table.Any

/-! # DNS engine server selection, RTT sampling, port/ID freshness and work bounds

Every top theorem connects the Aeneas translation of `engines/dns/src/lookup.rs`,
`engines/dns/src/rtt.rs`, `engines/dns/src/tick.rs` and `engines/dns/src/retry.rs`
directly to `DnsProtoSpec` and `DnsResolver` (RFC 1034 5.2.3, RFC 1035 4.2.1/7.1-7.3,
RFC 1123 6.1.3.3, RFC 5452 9.2, RFC 7766 6.2.1).

* `lookup_valid_rfc`: `lookup::valid` accepts a request only if its QNAME is
  `Dns.Name.Valid`, it is not a zone transfer (`Dns.AxfrQueryTransportOk`), and
  every configured server is `Dns.Endpoint.Valid`.
* `first_next_rfc`: `lookup::first_next` selects a server meeting
  `Dns.Resolver.NextAddressRecommended` (RFC 1035 7.2: in the live eligible SLIST,
  and not yet tried in this round unless all eligible servers were tried).
* `sole_send_rtt_rfc`: `rtt::sole_send` meets `Dns.Resolver.RttSampleOk`
  (RFC 1035 7.3: gives a sample `now - sent` only when there is a single
  transmission on that route, never from an ambiguous retransmission).
* `udp_route_rfc`: `tick::Dns::udp_route` selects a UDP route whose port meets
  `Dns.QueryPortRange`, is not in `cfg.excluded`, has `Dns.Endpoint.SameFamily`
  with the server, and has a fresh `(route, id)`.
* `expire_exhausted_rfc`: `tick::Dns::expire` finishes a lookup whose deadline
  has passed or whose work counter reached zero (`Dns.Resolver.RetryExhaustionOk`
  and `Dns.Resolver.TemporaryFailureNotAbsence`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineRetry

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {S A : Std.Usize}

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

local macro "portOf(" p:term ")" : term =>
  `(Fin.mk ($p).bv.toNat ($p).bv.isLt)

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-! ## `lookup.valid` -/

/-- RFC 1035 2.3.4, 4.2.1 and RFC 791/8200: `lookup::valid` accepts a request
only when its QNAME is `Dns.Name.Valid`, it is never AXFR (so
`Dns.AxfrQueryTransportOk` holds even over UDP), it has at least one server,
and every server meets `Dns.Endpoint.Valid`. -/
theorem lookup_valid_rfc (req : Lookup S)
    (hok : lookup.valid req = ok true) :
    (∃ n : Dns.Name, Dns.Name.Valid n ∧
      (req.question.name.wire.val.take req.question.name.len.val).map
        (fun b : Std.U8 => UInt8.ofBitVec b.bv) = Dns.Name.flat n) ∧
    (∀ (m : Dns.Message) (qn : Dns.Question), m.question = [qn] →
      qn.qtype.val = req.question.qtype.val → Dns.AxfrQueryTransportOk m .udp) ∧
    0 < min req.server_count.val S.val ∧
    (∀ i (hi : i < S.val), i < min req.server_count.val S.val →
      Dns.Endpoint.Valid epOf(req.servers.val[i]'(by rw [req.servers.property]; exact hi))) := by
  obtain ⟨bn, hbn, hbn_iff⟩ := DnsEngineNames.name_valid_rfc req.question.name
  have hv : ∀ e : Endpoint, ∃ b, Endpoint.valid e = ok b ∧
      (b = true ↔ Dns.Endpoint.Valid epOf(e)) := fun e => DnsEngineConfig.endpoint_valid_rfc e
  have heq := DnsEffect.Lookup.valid_eq req bn hbn (fun e => Classical.choose (hv e))
    DnsEffect.Lib.endpointSame (fun e _ => (Classical.choose_spec (hv e)).1)
    (fun a _ b _ => DnsEffect.Lib.endpoint_same_eq a b)
  rw [hok] at heq
  have hall := (DnsEffect.Lib.ok_inj heq).symm
  simp only [Bool.and_eq_true] at hall
  obtain ⟨⟨⟨hbn_t, htr⟩, hnz⟩, hok_s⟩ := hall
  have hcv := DnsEffect.Lookup.serverCount_val req
  have hnz' : (DnsEffect.Lookup.serverCount req).val ≠ 0 := of_decide_eq_true hnz
  refine ⟨hbn_iff.mp hbn_t, ?_, by omega, ?_⟩
  · intro m qn hmq hqt hax
    obtain ⟨q', hq', hq'ax⟩ := hax
    rw [hmq, List.mem_singleton] at hq'
    subst hq'
    have h252 : req.question.qtype = 252#u16 :=
      UScalar.eq_of_val_eq (by rw [← hqt, hq'ax]; rfl)
    have htt : DnsEffect.Lookup.transferType req = true := by
      simp [DnsEffect.Lookup.transferType, h252]
    rw [htt] at htr
    exact absurd htr (by decide)
  · intro i hi hlt
    unfold DnsEffect.Lookup.serversOk at hok_s
    rw [List.all_eq_true] at hok_s
    have hok_i := hok_s i (List.mem_range.mpr (by omega))
    unfold DnsEffect.Lookup.serverOk at hok_i
    have hval := ((Bool.and_eq_true _ _).mp hok_i).1
    have hl : i < req.servers.val.length := by rw [req.servers.property]; exact hi
    have hget : req.servers.val.getD i Endpoint.ZERO = req.servers.val[i]'hl := by
      simp [List.getD, List.getElem?_eq_getElem hl]
    rw [hget] at hval
    exact (Classical.choose_spec (hv _)).2.mp hval

/-! ## `lookup.first_next` -> `Dns.Resolver.NextAddressRecommended` -/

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
      rw [List.mem_map] at hmem
      obtain ⟨idx, hidx_mem, hidx_eq⟩ := hmem
      rw [List.mem_iff_getElem] at hidx_mem
      obtain ⟨j, hj, hj_eq⟩ := hidx_mem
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

/-! ## `rtt.sole_send` -> `Dns.Resolver.RttSampleOk` -/

theorem route_same_total (r1 r2 : Route) : ∃ b, Route.same r1 r2 = ok b :=
  ⟨_, DnsEffect.Lib.route_same_eq r1 r2⟩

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

private theorem sole_send_scan_spec (p : Pending S A) (route : Route)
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
        · obtain ⟨b, hb⟩ := route_same_total hd.route route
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
    obtain ⟨bs, hbs⟩ := route_same_total (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)).route route
    obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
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
      obtain ⟨found1, hfound1, hfound1v⟩ := usize_add_ok found 1#usize (by scalar_tac)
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
  obtain ⟨⟨found, sent⟩, hscan, hspec⟩ := sole_send_scan_spec p route hac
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
