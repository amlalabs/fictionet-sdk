import FictionetEngineDns
import DnsEngine.Effect.Config
import DnsEngine.Effect.Names
import Dns.Witnesses.Fixtures
import Dns.Spec.Resolver
import Dns.Facts.ProtoSpec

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

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

local macro "portOf(" p:term ")" : term =>
  `(Fin.mk ($p).bv.toNat ($p).bv.isLt)

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-! ## `lookup.valid` -/

private theorem servers_valid_loop_sound {S : Std.Usize} (servers : Array Endpoint S)
    (count : Std.Usize) (_hc : count.val ≤ S.val) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = count.val →
      lookup.servers_valid_loop servers count at_ = ok true →
      ∀ i (hi : i < S.val), at_.val ≤ i → i < count.val →
        Dns.Endpoint.Valid epOf(servers.val[i]'(by rw [servers.property]; exact hi)) := by
  intro k
  induction k with
  | zero =>
    intro at_ hk _ i _ h1 h2; omega
  | succ k ih =>
    intro at_ hk hok i hi h1 h2
    have hlt : at_ < count := by scalar_tac
    have hltS : at_ < S := by scalar_tac
    have hltSv : at_.val < S.val := by scalar_tac
    have hidx : Array.index_usize servers at_ = ok (servers.val[at_.val]'(by rw [servers.property]; exact hltSv)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [servers.property]; exact hltSv)]
    obtain ⟨bv, hbv, hbv_iff⟩ := DnsEngineConfig.endpoint_valid_rfc
      (servers.val[at_.val]'(by rw [servers.property]; exact hltSv))
    unfold lookup.servers_valid_loop at hok
    simp only [hlt, hltS, ↓reduceIte, hidx, bind_ok, hbv] at hok
    cases bv with
    | false => simp at hok
    | true =>
      simp only [↓reduceIte] at hok
      obtain ⟨bdup, hdup, hok⟩ := bind_eq_ok hok
      cases bdup with
      | true => simp at hok
      | false =>
        obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
        simp only [↓reduceIte, hat1, bind_ok] at hok
        by_cases hia : i = at_.val
        · subst hia; exact hbv_iff.mp rfl
        · exact ih at1 (by simp at hat1v; omega) hok i hi (by simp at hat1v; omega) h2

/-- RFC 1035 2.3.4, 4.2.1 and RFC 791/8200: `lookup::valid` accepts a request
only when its QNAME is `Dns.Name.Valid`, it is never AXFR (so
`Dns.AxfrQueryTransportOk` holds even over UDP), it has at least one server,
and every server meets `Dns.Endpoint.Valid`. -/
theorem lookup_valid_rfc {S : Std.Usize} (req : Lookup S)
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
  unfold lookup.valid at hok
  simp only [hbn, bind_ok] at hok
  cases bn with
  | false => simp at hok
  | true =>
    simp only [↓reduceIte] at hok
    split at hok
    · simp at hok
    rename_i hnotaxfr
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnotaxfr
    have hcount_eq : lookup.server_count req =
        ok (if req.server_count < S then req.server_count else S) := by
      unfold lookup.server_count; split <;> rfl
    set cnt := if req.server_count < S then req.server_count else S
    have hcnt_val : cnt.val = min req.server_count.val S.val := by
      by_cases hlt : req.server_count < S
      · have hltv : req.server_count.val < S.val := by scalar_tac
        simp [cnt, hlt, Nat.min_eq_left (Nat.le_of_lt hltv)]
      · have hgev : S.val ≤ req.server_count.val := by scalar_tac
        simp [cnt, hlt, Nat.min_eq_right hgev]
    simp only [hcount_eq, bind_ok] at hok
    split at hok
    · simp at hok
    rename_i hnz
    have hcnt_pos : 0 < min req.server_count.val S.val := by
      rw [← hcnt_val]
      have : cnt.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq h)
      omega
    have hsv := servers_valid_loop_sound req.servers cnt (by omega) cnt.val 0#usize (by simp) hok
    refine ⟨hbn_iff.mp rfl, ?_, hcnt_pos, fun i hi hlt => hsv i hi (Nat.zero_le _) (by omega)⟩
    intro m qn hmq hqt hax
    obtain ⟨q', hq', hq'ax⟩ := hax
    rw [hmq, List.mem_singleton] at hq'
    subst hq'
    have h252 : req.question.qtype = 252#u16 :=
      UScalar.eq_of_val_eq (by rw [← hqt, hq'ax]; rfl)
    exact False.elim (hnotaxfr.2 (decide_eq_true h252))

/-! ## `lookup.first_next` -> `Dns.Resolver.NextAddressRecommended` -/

private theorem round_place_loop_spec {S A : Std.Usize} (p : Pending S A) (srv : Std.Usize)
    (hrc : p.round_count.val ≤ S.val) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = p.round_count.val →
      ∃ pos, lookup.round_place_loop p srv at_ = ok pos ∧
        (pos.val < p.round_count.val ↔
          ∃ (j : Nat) (hj : j < S.val), at_.val ≤ j ∧ j < p.round_count.val ∧
            (p.round.val[j]'(by rw [p.round.property]; exact hj)).val = srv.val) := by
  intro k
  induction k with
  | zero =>
    intro at_ hk
    have hge : ¬ (at_ < p.round_count) := by scalar_tac
    refine ⟨p.round_count, by unfold lookup.round_place_loop; simp [hge], ?_⟩
    constructor
    · intro h; omega
    · rintro ⟨j, _, h1, h2, -⟩; omega
  | succ k ih =>
    intro at_ hk
    have hlt : at_ < p.round_count := by scalar_tac
    have hltS : at_ < S := by scalar_tac
    have hltSv : at_.val < S.val := by scalar_tac
    have hidx : Array.index_usize p.round at_ = ok (p.round.val[at_.val]'(by rw [p.round.property]; exact hltSv)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [p.round.property]; exact hltSv)]
    have hcast : (UScalar.cast .Usize (p.round.val[at_.val]'(by rw [p.round.property]; exact hltSv))).val =
        (p.round.val[at_.val]'(by rw [p.round.property]; exact hltSv)).val := by scalar_tac
    by_cases heq : UScalar.cast .Usize (p.round.val[at_.val]'(by rw [p.round.property]; exact hltSv)) = srv
    · refine ⟨at_, ?_, ?_⟩
      · unfold lookup.round_place_loop; simp [hlt, hltS, hidx, lift, bind_ok, heq]
      · constructor
        · intro _
          exact ⟨at_.val, hltSv, le_refl _, by omega, by rw [← hcast, heq]⟩
        · intro _; omega
    · obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
      obtain ⟨pos, hpos, hiff⟩ := ih at1 (by simp at hat1v; omega)
      refine ⟨pos, ?_, ?_⟩
      · unfold lookup.round_place_loop; simp [hlt, hltS, hidx, lift, bind_ok, heq, hat1, hpos]
      · rw [hiff]
        constructor
        · rintro ⟨j, hj, h1, h2, hv⟩
          exact ⟨j, hj, by simp at hat1v; omega, h2, hv⟩
        · rintro ⟨j, hj, h1, h2, hv⟩
          by_cases hja : j = at_.val
          · subst hja
            exact absurd (UScalar.eq_of_val_eq (by rw [hcast, hv])) heq
          · exact ⟨j, hj, by simp at hat1v; omega, h2, hv⟩

private theorem first_next_loop_sound {S A : Std.Usize} (p : Pending S A) (retry : Std.U32)
    (all_in : Bool) (count : Std.Usize) (_hc : count.val ≤ S.val) :
    ∀ (k : Nat) (srv : Std.Usize), srv.val + k = count.val →
      ∀ res, lookup.first_next_loop p.request p.current p.attempts p.attempt_count p.removed
        p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next p.remaining
        p.tcp p.edns p.udp_size p.middle_size_tried p.preferred retry all_in count srv = ok res →
      res.val < count.val →
      srv.val ≤ res.val ∧ lookup.is_next p res retry all_in = ok true := by
  intro k
  induction k with
  | zero =>
    intro srv hk res hres hlt
    have hge : ¬ (srv < count) := by scalar_tac
    unfold lookup.first_next_loop at hres
    simp [hge] at hres
    subst hres; omega
  | succ k ih =>
    intro srv hk res hres hlt
    have hlt_s : srv < count := by scalar_tac
    unfold lookup.first_next_loop at hres
    simp only [hlt_s, ↓reduceIte] at hres
    obtain ⟨b, his, hres⟩ := bind_eq_ok hres
    cases b with
    | true =>
      simp at hres; subst hres
      exact ⟨le_refl _, his⟩
    | false =>
      obtain ⟨srv1, hsrv1, hsrv1v⟩ := usize_add_ok srv 1#usize (by scalar_tac)
      simp only [↓reduceIte, hsrv1, bind_ok] at hres
      obtain ⟨hge, hok⟩ := ih srv1 (by simp at hsrv1v; omega) res hres hlt
      exact ⟨by simp at hsrv1v; omega, hok⟩

private theorem all_in_round_loop_sound {S A : Std.Usize} (p : Pending S A) (retry : Std.U32)
    (count : Std.Usize) (_hc : count.val ≤ S.val) :
    ∀ (k : Nat) (srv : Std.Usize), srv.val + k = count.val →
      lookup.all_in_round_loop p.request p.current p.attempts p.attempt_count p.removed
        p.round p.round_count p.sent p.sent_count p.udp_sends p.tcp_sends p.next p.server_next p.remaining
        p.tcp p.edns p.udp_size p.middle_size_tried p.preferred retry count srv = ok true →
      ∀ s : Std.Usize, srv.val ≤ s.val → s.val < count.val →
        lookup.eligible p s retry = ok true → lookup.in_round p s = ok true := by
  intro k
  induction k with
  | zero =>
    intro srv hk _ s h1 h2; omega
  | succ k ih =>
    intro srv hk hall s h1 h2 hel
    have hlt_s : srv < count := by scalar_tac
    unfold lookup.all_in_round_loop at hall
    simp only [hlt_s, ↓reduceIte] at hall
    obtain ⟨be, he, hall⟩ := bind_eq_ok hall
    obtain ⟨srv1, hsrv1, hsrv1v⟩ := usize_add_ok srv 1#usize (by scalar_tac)
    cases be with
    | false =>
      simp only [↓reduceIte, hsrv1, bind_ok] at hall
      by_cases hs : s.val = srv.val
      · have hs' : s = srv := UScalar.eq_of_val_eq hs
        subst hs'; rw [he, ok.injEq] at hel; cases hel
      · exact ih srv1 (by simp at hsrv1v; omega) hall s (by simp at hsrv1v; omega) h2 hel
    | true =>
      simp only [↓reduceIte] at hall
      obtain ⟨bi, hi, hall⟩ := bind_eq_ok hall
      cases bi with
      | false => simp at hall
      | true =>
        simp only [↓reduceIte, hsrv1, bind_ok] at hall
        by_cases hs : s.val = srv.val
        · have hs' : s = srv := UScalar.eq_of_val_eq hs
          subst hs'; exact hi
        · exact ih srv1 (by simp at hsrv1v; omega) hall s (by simp at hsrv1v; omega) h2 hel

/-- RFC 1035 7.2: when `lookup::first_next` selects a server (with no TCP
preference and `all_in` from `lookup::all_in_round`), that server's endpoint
meets `Dns.Resolver.NextAddressRecommended`: it is in the eligible server list
and has not been tried in this round unless every eligible server has been tried. -/
theorem first_next_rfc {S A : Std.Usize} (p : Pending S A) (retry : Std.U32)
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
  have hcnt : lookup.server_count p.request =
      ok (if p.request.server_count < S then p.request.server_count else S) := by
    unfold lookup.server_count; split <;> rfl
  set cnt := if p.request.server_count < S then p.request.server_count else S
  have hcnt_val : cnt.val = min p.request.server_count.val S.val := by
    by_cases h : p.request.server_count < S
    · have hltv : p.request.server_count.val < S.val := by scalar_tac
      simp [cnt, h, Nat.min_eq_left (Nat.le_of_lt hltv)]
    · have hgev : S.val ≤ p.request.server_count.val := by scalar_tac
      simp [cnt, h, Nat.min_eq_right hgev]
  unfold lookup.first_next at hfirst
  simp only [hcnt, bind_ok] at hfirst
  obtain ⟨-, his⟩ := first_next_loop_sound p retry all_in cnt (by omega) cnt.val 0#usize
    (by simp) srv hfirst (by omega)
  unfold lookup.is_next at his
  obtain ⟨be, hel, his⟩ := bind_eq_ok his
  cases be with
  | false => simp at his
  | true =>
    simp only [↓reduceIte, hpref] at his
    have hin_mem : ∀ (i : Nat) (hi : i < min p.request.server_count.val S.val),
        (match p.request.servers.val[i]? with | some e => epOf(e) | none => epOf(Endpoint.ZERO)) ∈
          (p.round.val.take p.round_count.val).map
            (fun idx : Std.U8 => match p.request.servers.val[idx.val]? with | some e => epOf(e) | none => epOf(Endpoint.ZERO)) ↔
        lookup.in_round p (UScalar.ofNatCore i (by have := S.hBounds; omega)) = ok true := by
      intro i hi
      have hiS : i < S.val := by omega
      set iU : Std.Usize := UScalar.ofNatCore i (by have := S.hBounds; omega)
      obtain ⟨pos, hpos, hpos_iff⟩ := round_place_loop_spec p iU hrc p.round_count.val 0#usize (by simp)
      have hir : lookup.in_round p iU = ok (decide (pos < p.round_count)) := by
        unfold lookup.in_round lookup.round_place; simp [hpos]
      rw [hir, ok.injEq, decide_eq_true_eq]
      have hlt_iff : (pos < p.round_count) ↔ pos.val < p.round_count.val := by
        constructor <;> intro h <;> scalar_tac
      rw [hlt_iff, hpos_iff]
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
        exact ⟨j, hjS, Nat.zero_le _, hjrc, by rw [hj_eq, heq_i]; rfl⟩
      · rintro ⟨j, hjS, _, hjrc, hjeq⟩
        rw [List.mem_map]
        refine ⟨p.round.val[j]'(by rw [p.round.property]; exact hjS), ?_, ?_⟩
        · rw [List.mem_iff_getElem]
          exact ⟨j, by simp [List.length_take, p.round.property]; omega, by simp [List.getElem_take]⟩
        · have hjeq' : (p.round.val[j]'(by rw [p.round.property]; exact hjS)).val = i := hjeq
          rw [hjeq']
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
        simp only [Bool.false_eq_true, ↓reduceIte] at his
        obtain ⟨bi, hir, his⟩ := bind_eq_ok his
        simp only [ok.injEq] at his
        cases bi with
        | true => simp at his
        | false =>
          intro hm
          have ht := (hin_mem srv.val hlt).mp hm
          rw [hsrv_eq, hir, ok.injEq] at ht; cases ht
      | true =>
        right
        unfold lookup.all_in_round at hall
        simp only [hcnt, bind_ok] at hall
        have hall_s := all_in_round_loop_sound p retry cnt (by omega) cnt.val 0#usize (by simp) hall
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
        exact (hin_mem i hi_lt).mpr (hall_s iU (Nat.zero_le _) (by change i < cnt.val; omega) hel_i)

/-! ## `rtt.sole_send` -> `Dns.Resolver.RttSampleOk` -/

theorem route_same_total (r1 r2 : Route) : ∃ b, Route.same r1 r2 = ok b := by
  cases r1 <;> cases r2
  · rename_i l1 rem1 l2 rem2
    obtain ⟨b1, hb1, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc l1 l2
    obtain ⟨b2, hb2, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc rem1 rem2
    unfold Route.same Endpoint.same
    by_cases hp1 : l1.port = l2.port <;> by_cases hp2 : rem1.port = rem2.port <;>
      simp [hp1, hp2, hb1, hb2]
    cases b1 <;> simp
  · exact ⟨false, by unfold Route.same; rfl⟩
  · exact ⟨false, by unfold Route.same Route.is_tcp; rfl⟩
  · exact ⟨_, by unfold Route.same Route.is_tcp; rfl⟩

private theorem sole_send_loop_spec {S A : Std.Usize} (p : Pending S A) (route : Route)
    (hac : p.attempt_count.val ≤ A.val) :
    ∀ (k : Nat) (at_ found : Std.Usize) (sent : Std.U64),
      at_.val + k = p.attempt_count.val →
      found.val ≤ at_.val →
      (found.val = 1 → ∃ (j : Nat) (hj : j < A.val), j < at_.val ∧
        Route.same (p.attempts.val[j]'(by rw [p.attempts.property]; exact hj)).route route = ok true ∧
        (p.attempts.val[j]'(by rw [p.attempts.property]; exact hj)).sent = sent ∧
        ∀ j' (hj' : j' < A.val), j' < at_.val →
          Route.same (p.attempts.val[j']'(by rw [p.attempts.property]; exact hj')).route route = ok true → j' = j) →
      (found.val = 0 → ∀ j (hj : j < A.val), j < at_.val →
        Route.same (p.attempts.val[j]'(by rw [p.attempts.property]; exact hj)).route route = ok false) →
      ∃ res, rtt.sole_send_loop p route found sent at_ = ok res ∧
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
    refine ⟨(found, sent), by unfold rtt.sole_send_loop; simp [hge], ?_⟩
    intro hf1
    obtain ⟨j, hjA, hj, hsame, hjsent, huniq⟩ := h1 hf1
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
    have hidx : Array.index_usize p.attempts at_ = ok (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [p.attempts.property]; exact hltAv)]
    obtain ⟨bs, hbs⟩ := route_same_total (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)).route route
    obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
    cases bs with
    | false =>
      obtain ⟨res, hres, hspec⟩ := ih at1 found sent (by simp at hat1v; omega)
        (by simp at hat1v; omega)
        (fun hf1 => by
          obtain ⟨j, hjA, hj, hs, hjs, hu⟩ := h1 hf1
          refine ⟨j, hjA, by simp at hat1v; omega, hs, hjs, fun j' hj'A hj' hs' => ?_⟩
          by_cases hje : j' = at_.val
          · subst hje; rw [hbs, ok.injEq] at hs'; cases hs'
          · exact hu j' hj'A (by simp at hat1v; omega) hs')
        (fun hf0 j hjA hj => by
          by_cases hje : j = at_.val
          · subst hje; exact hbs
          · exact h0 hf0 j hjA (by simp at hat1v; omega))
      refine ⟨res, ?_, hspec⟩
      unfold rtt.sole_send_loop rtt.tally
      simp [hlt, hidx, hbs, hat1, hres]
    | true =>
      obtain ⟨found1, hfound1, hfound1v⟩ := usize_add_ok found 1#usize (by scalar_tac)
      obtain ⟨res, hres, hspec⟩ := ih at1 found1
        (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)).sent
        (by simp at hat1v; omega)
        (by simp at hat1v hfound1v; omega)
        (fun hf1 => by
          have hf0 : found.val = 0 := by simp at hfound1v; omega
          refine ⟨at_.val, hltAv, by simp at hat1v; omega, hbs, rfl, fun j' hj'A hj' hs' => ?_⟩
          by_cases hje : j' = at_.val
          · exact hje
          · have := h0 hf0 j' hj'A (by simp at hat1v; omega)
            rw [this, ok.injEq] at hs'; cases hs')
        (fun hf0 => by simp at hfound1v; omega)
      refine ⟨res, ?_, hspec⟩
      unfold rtt.sole_send_loop rtt.tally
      simp [hlt, hidx, hbs, hfound1, hat1, hres]

/-- RFC 1035 7.3: `rtt::sole_send` produces an RTT sample `now - sent` only
when there is a single transmission on `route` (never from an ambiguous
retransmission), meeting `Dns.Resolver.RttSampleOk`. -/
theorem sole_send_rtt_rfc {S A : Std.Usize} (p : Pending S A) (route : Route)
    (now : Std.U64) (hac : p.attempt_count.val ≤ A.val) :
    ∃ opt, rtt.sole_send p route = ok opt ∧
      Dns.Resolver.RttSampleOk
        (((p.attempts.val.take p.attempt_count.val).filter
            (fun a => match Option.ofResult (Route.same a.route route) with
              | some true => true | _ => false)).map
            (fun a => a.sent.val))
        none now.val
        (opt.map fun s => now.val - s.val) := by
  obtain ⟨⟨found, sent⟩, hloop, hspec⟩ := sole_send_loop_spec p route hac
    p.attempt_count.val 0#usize 0#usize 0#u64 (by simp) (by simp)
    (fun h => by simp at h) (fun _ j _ hj => by simp at hj)
  by_cases hf : found = 1#usize
  · refine ⟨some sent, ?_, ?_⟩
    · unfold rtt.sole_send; simp [hloop, hf]
    · intro s hs
      simp only [Option.map_some, Option.some.injEq] at hs
      right
      refine ⟨sent.val, hspec (by rw [hf]; rfl), hs.symm⟩
  · refine ⟨none, ?_, ?_⟩
    · unfold rtt.sole_send; simp [hloop, hf]
    · intro s hs; cases hs

/-! ## `tick.Dns.udp_route` and `tick.Dns.expire` -/

private theorem udp_source_loop_sound {L S A C Q P X : Std.Usize}
    (self : Dns L S A C Q P X) (id port : Std.U16) (remote : Endpoint) (wanted : Address) :
    ∀ (k : Nat) (src : Std.Usize), src.val + k = self.config.source_count.val →
      ∀ r, tick.Dns.udp_source_loop self.now self.connection_count self.opening_count
        self.client_credits self.draw self.server_idle self.output
        self.config self.lookups.rows self.lookups.order
        self.lookups.count self.rtts self.connections self.opening id port remote wanted src =
          ok (some r) →
      ∃ loc, r = .Udp loc remote ∧ loc.port = port ∧
        Dns.Endpoint.SameFamily epOf(loc) epOf(remote) ∧
        tick.Dns.fresh self r id = ok true := by
  intro k
  induction k with
  | zero =>
    intro src hk r hok
    have hge : ¬ (src < self.config.source_count) := by scalar_tac
    unfold tick.Dns.udp_source_loop at hok; simp [hge] at hok
  | succ k ih =>
    intro src hk r hok
    have hlt : src < self.config.source_count := by scalar_tac
    unfold tick.Dns.udp_source_loop at hok
    simp only [hlt, ↓reduceIte] at hok
    obtain ⟨src1, hsrc1, hsrc1v⟩ := usize_add_ok src 1#usize (by scalar_tac)
    by_cases hP : src < P
    · simp only [hP, ↓reduceIte] at hok
      have hPv : src.val < P.val := by scalar_tac
      have hidx : Array.index_usize self.config.sources src =
          ok (self.config.sources.val[src.val]'(by rw [self.config.sources.property]; exact hPv)) := by
        simp [Array.index_usize, Slice.index_usize,
          List.getElem?_eq_getElem (by rw [self.config.sources.property]; exact hPv)]
      simp only [hidx, bind_ok] at hok
      set from_ := self.config.sources.val[src.val]'(by rw [self.config.sources.property]; exact hPv)
      obtain ⟨bfit, hfit, hok⟩ := bind_eq_ok hok
      cases bfit with
      | true =>
        have hw : from_.wide = remote.wide := by
          unfold tick.fits at hfit
          by_contra hne
          simp [hne] at hfit
        simp only [↓reduceIte] at hok
        obtain ⟨bf, hfr, hok⟩ := bind_eq_ok hok
        cases bf with
        | true =>
          simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hok
          subst hok
          refine ⟨{ from_ with port }, by simp [hw], rfl, ?_, hfr⟩
          simp [Dns.Endpoint.SameFamily, hw, List.length_map, List.length_take,
            from_.addr.property, remote.addr.property]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hsrc1, bind_ok] at hok
          exact ih src1 (by simp at hsrc1v; omega) r hok
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hsrc1, bind_ok] at hok
        exact ih src1 (by simp at hsrc1v; omega) r hok
    · simp only [hP, ↓reduceIte, hsrc1, bind_ok] at hok
      exact ih src1 (by simp at hsrc1v; omega) r hok

private theorem udp_route_loop_sound {L S A C Q P X : Std.Usize}
    (self : Dns L S A C Q P X) (slot : Std.Usize) (all_in : Bool) (id port : Std.U16)
    (count : Std.Usize) (hslot : slot.val < L.val) :
    ∀ (k : Nat) (srv : Std.Usize), srv.val + k = count.val →
      ∀ res, tick.Dns.udp_route_loop self.now self.connection_count self.opening_count
        self.client_credits self.draw self.server_idle self.output
        self.config.work_limit self.config.max_retained
        self.config.max_lookups self.config.udp_receive self.config.udp_minimum
        self.config.no_history self.config.retry_limit self.config.tcp_wait
        self.config.server_idle self.config.sources self.config.source_count
        self.config.excluded self.config.excluded_count
        self.config.unicast self.config.unicast_count self.lookups.rows
        self.lookups.order self.lookups.count self.rtts self.connections self.opening
        slot all_in id port self.config.retry_limit count srv = ok (some res) →
      ∃ loc rem, res.2 = .Udp loc rem ∧ loc.port = port ∧
        Dns.Endpoint.SameFamily epOf(loc) epOf(rem) ∧
        tick.Dns.fresh self res.2 id = ok true := by
  intro k
  induction k with
  | zero =>
    intro srv hk res hok
    have hge : ¬ (srv < count) := by scalar_tac
    unfold tick.Dns.udp_route_loop at hok; simp [hge] at hok
  | succ k ih =>
    intro srv hk res hok
    have hlt : srv < count := by scalar_tac
    have hidx : Array.index_usize self.lookups.rows slot =
        ok (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [self.lookups.rows.property]; exact hslot)]
    obtain ⟨srv1, hsrv1, hsrv1v⟩ := usize_add_ok srv 1#usize (by scalar_tac)
    unfold tick.Dns.udp_route_loop at hok
    simp only [hlt, ↓reduceIte, hidx, bind_ok] at hok
    set prow := self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot)
    obtain ⟨b, his, hok⟩ := bind_eq_ok hok
    obtain ⟨b1, hrdy, hok⟩ := bind_eq_ok hok
    cases hbb : (b && b1) with
    | false =>
      simp only [hbb, Bool.false_eq_true, ↓reduceIte, hsrv1, bind_ok] at hok
      exact ih srv1 (by simp at hsrv1v; omega) res hok
    | true =>
      simp only [hbb, ↓reduceIte] at hok
      obtain ⟨oroute, hsrc, hok⟩ := bind_eq_ok hok
      cases oroute with
      | none =>
        simp only [hsrv1, bind_ok] at hok
        exact ih srv1 (by simp at hsrv1v; omega) res hok
      | some route =>
        simp only [ok.injEq, Option.some.injEq] at hok
        subst hok
        unfold tick.Dns.udp_source at hsrc
        split at hsrc
        · simp at hsrc
        rename_i hnsrv
        have hltS : srv.val < S.val := by scalar_tac
        have hrem_idx : Array.index_usize prow.request.servers srv =
            ok (prow.request.servers.val[srv.val]'(by rw [prow.request.servers.property]; exact hltS)) := by
          simp [Array.index_usize, Slice.index_usize,
            List.getElem?_eq_getElem (by rw [prow.request.servers.property]; exact hltS)]
        have hwant_idx : Array.index_usize prow.request.sources srv =
            ok (prow.request.sources.val[srv.val]'(by rw [prow.request.sources.property]; exact hltS)) := by
          simp [Array.index_usize, Slice.index_usize,
            List.getElem?_eq_getElem (by rw [prow.request.sources.property]; exact hltS)]
        simp only [hidx, bind_ok, hrem_idx, hwant_idx] at hsrc
        obtain ⟨loc, hloc⟩ := udp_source_loop_sound self id port _ _ self.config.source_count.val 0#usize (by simp) route hsrc
        exact ⟨loc, _, hloc⟩

/-- RFC 5452 9.2, RFC 791 3.1, RFC 8200 3: when `tick::Dns::udp_route` selects
a UDP route, its source port lies in `Dns.QueryPortRange`, is not in the
configured exclusions, has `Dns.Endpoint.SameFamily` with the server, and is
fresh (`tick::Dns::fresh`) for `id`. -/
theorem udp_route_rfc {L S A C Q P X : Std.Usize}
    (self : Dns L S A C Q P X) (slot : Std.Usize) (all_in : Bool)
    (id port : Std.U16) (srv : Std.Usize) (route : Route)
    (hslot : slot.val < L.val)
    (hx : self.config.excluded_count.val ≤ X.val)
    (hroute : tick.Dns.udp_route self slot all_in id port = ok (some (srv, route))) :
    Dns.QueryPortRange portOf(port) ∧
    portOf(port) ∉ (self.config.excluded.val.take self.config.excluded_count.val).map
      (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt) ∧
    ∃ loc rem, route = .Udp loc rem ∧ loc.port = port ∧
      Dns.Endpoint.SameFamily epOf(loc) epOf(rem) ∧
      tick.Dns.fresh self route id = ok true := by
  obtain ⟨bu, hbu, hbu_iff, -⟩ := DnsEngineConfig.usable_port_rfc self.config port hx
  unfold tick.Dns.udp_route at hroute
  simp only [hbu, bind_ok] at hroute
  cases bu with
  | false => simp at hroute
  | true =>
    simp only [↓reduceIte] at hroute
    have hidx : Array.index_usize self.lookups.rows slot =
        ok (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [self.lookups.rows.property]; exact hslot)]
    simp only [hidx, bind_ok] at hroute
    set prow := self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot)
    obtain ⟨bpt, hpt, hroute⟩ := bind_eq_ok hroute
    cases bpt with
    | true => simp at hroute
    | false =>
      have hcnt : lookup.server_count prow.request =
          ok (if prow.request.server_count < S then prow.request.server_count else S) := by
        unfold lookup.server_count; split <;> rfl
      set cnt := if prow.request.server_count < S then prow.request.server_count else S
      simp only [Bool.false_eq_true, ↓reduceIte, hcnt, bind_ok] at hroute
      obtain ⟨hrange, hnex⟩ := hbu_iff.mp rfl
      refine ⟨hrange, hnex, ?_⟩
      exact udp_route_loop_sound self slot all_in id port cnt hslot cnt.val 0#usize (by simp) (srv, route) hroute

/-- RFC 1035 7.1: when a lookup's work counter has reached 0 (`remaining = 0`,
having used all `lim.work` units of `Dns.Resolver.RequestLimits`) after its last
transmission, while `self.now < row.next` (the reply to its last send is still in
flight) and `self.now < row.request.deadline`, `tick::Dns::expire` returns
`(false, self)` and waits for the in-flight reply instead of exhausting the
lookup prematurely. -/
theorem expire_waits_in_flight_rfc {L S A C Q P X : Std.Usize}
    (self : Dns L S A C Q P X) (at_ : Std.Usize) (slot : Std.Usize)
    (lim : Dns.Resolver.RequestLimits)
    (hlim : lim.work = self.config.work_limit.val)
    (hslot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hslot_lt : slot.val < L.val)
    (hrem : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).remaining = 0#u32)
    (hwait : self.now.val < (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next.val)
    (hdl : self.now.val < (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).request.deadline.val) :
    tick.Dns.expire self at_ = ok (false, self) ∧
      self.config.work_limit.val -
        (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).remaining.val =
        lim.work := by
  have hnslot : ¬ (slot >= L) := by scalar_tac
  have hidx : Array.index_usize self.lookups.rows slot =
      ok (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)) := by
    simp [Array.index_usize, Slice.index_usize,
      List.getElem?_eq_getElem (by rw [self.lookups.rows.property]; exact hslot_lt)]
  have hndl : ¬ ((self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).request.deadline <= self.now) := by
    scalar_tac
  have hnnxt : ¬ ((self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next <= self.now) := by
    scalar_tac
  refine ⟨?_, ?_⟩
  · unfold tick.Dns.expire
    simp only [hslot_eq, bind_ok, hnslot, ↓reduceIte, hidx, hndl, hrem, hnnxt,
      decide_true, decide_false, Bool.and_false, Bool.false_eq_true]
  · simp [hrem, hlim]

/-- RFC 1035 7.1, RFC 1123 6.1.3.3, RFC 1034 5.2.3: when a lookup's work
counter reaches zero (`remaining = 0`) and its wait timer has elapsed
(`row.next ≤ self.now`), `tick::Dns::expire` stops the lookup (`stopped = true`)
and finishes it with `Failure.Timeout` or `Failure.Exhausted` (the actual failure
`why` passed to `tick::Dns::finish`), whose `Dns.Resolver.Result` meets
`Dns.Resolver.RetryExhaustionOk` (for the engine's configured `work_limit` and
`retry_limit`) and `Dns.Resolver.TemporaryFailureNotAbsence`. -/
theorem expire_exhausted_rfc {L S A C Q P X : Std.Usize}
    (self : Dns L S A C Q P X) (at_ : Std.Usize) (slot : Std.Usize)
    (retries : Nat)
    (hwork_pos : 0 < self.config.work_limit.val)
    (hret_two : 2 ≤ self.config.retry_limit.val)
    (hslot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hslot_lt : slot.val < L.val)
    (hrem : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).remaining = 0#u32)
    (hdue : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next.val ≤ self.now.val)
    (hret : retries ≤ self.config.retry_limit.val)
    (hfin : ∀ why, ∃ s', tick.Dns.finish self at_ why = ok s') :
    ∃ stopped why self', tick.Dns.expire self at_ = ok (stopped, self') ∧
      tick.Dns.finish self at_ why = ok self' ∧
      Dns.Resolver.RetryExhaustionOk
        ⟨self.config.work_limit.val, self.config.retry_limit.val, hwork_pos, hret_two⟩
        (self.config.work_limit.val -
          (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).remaining.val)
        retries false (!stopped)
        (decide ((match why with
          | .NoData => Dns.Resolver.Result.dataNotFound
          | .NameError => Dns.Resolver.Result.nameError
          | _ => Dns.Resolver.Result.temporaryFailure) = .temporaryFailure)) ∧
      Dns.Resolver.TemporaryFailureNotAbsence none
        (match why with
          | .NoData => Dns.Resolver.Result.dataNotFound
          | .NameError => Dns.Resolver.Result.nameError
          | _ => Dns.Resolver.Result.temporaryFailure) := by
  have hnslot : ¬ (slot >= L) := by scalar_tac
  have hidx : Array.index_usize self.lookups.rows slot =
      ok (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)) := by
    simp [Array.index_usize, Slice.index_usize,
      List.getElem?_eq_getElem (by rw [self.lookups.rows.property]; exact hslot_lt)]
  have hnxt : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next <= self.now := by
    scalar_tac
  unfold tick.Dns.expire
  simp only [hslot_eq, bind_ok, hnslot, ↓reduceIte, hidx]
  by_cases hdl : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).request.deadline <= self.now
  · obtain ⟨s', hs'⟩ := hfin .Timeout
    refine ⟨true, .Timeout, s', by simp [hdl, hs'], hs', ?_, fun _ => ⟨by decide, by decide⟩⟩
    simp only [hrem, show (0#u32).val = 0 from rfl, Nat.sub_zero, decide_true]
    exact ⟨Nat.le_refl _, hret, fun _ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨s', hs'⟩ := hfin .Exhausted
    refine ⟨true, .Exhausted, s', by simp [hdl, hrem, hnxt, hs'], hs', ?_, fun _ => ⟨by decide, by decide⟩⟩
    simp only [hrem, show (0#u32).val = 0 from rfl, Nat.sub_zero, decide_true]
    exact ⟨Nat.le_refl _, hret, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Server `j` is removed when bit `j` of the row's mask is set. -/
theorem removed_spec {S A : Std.Usize} (p : Pending S A) (j : Std.Usize) :
    lookup.removed p j = ok (decide (j.val < 64 ∧ p.removed.val / 2 ^ j.val % 2 = 1)) := by
  unfold lookup.removed
  by_cases hj : j >= 64#usize
  · have : ¬ (j.val < 64) := by scalar_tac
    simp [hj, this]
  · have hjv : j.val < 64 := by scalar_tac
    obtain ⟨z, hz, hzv, -⟩ := ok_of_spec
      (UScalar.ShiftRight_spec (x := p.removed) (y := j) (by scalar_tac))
    have hand : (z &&& 1#u64).val = p.removed.val / 2 ^ j.val % 2 := by
      rw [UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hzv,
        Nat.shiftRight_eq_div_pow]
    simp only [hj, ↓reduceIte, hz, lift, bind_ok, bind_tc_ok]
    rcases Nat.mod_two_eq_zero_or_one (p.removed.val / 2 ^ j.val) with h | h
    · have hne : ¬ (z &&& 1#u64 = 1#u64) := fun he => by
        have := congrArg UScalar.val he
        rw [hand, h] at this
        simp at this
      simp [hne, h]
    · have he : z &&& 1#u64 = 1#u64 := UScalar.eq_of_val_eq (by rw [hand, h]; rfl)
      simp [he, h, hjv]

/-- The sends to server `j` a row counts on transport `tcp`: none past the table. -/
def sentOn {S A : Std.Usize} (p : Pending S A) (j : Std.Usize) (tcp : Bool) : Nat :=
  if tcp then (p.tcp_sends.val.getD j.val 0#u32).val else (p.udp_sends.val.getD j.val 0#u32).val

theorem sends_spec {S A : Std.Usize} (p : Pending S A) (j : Std.Usize) (tcp : Bool) :
    ∃ v, lookup.sends p j tcp = ok v ∧ v.val = sentOn p j tcp := by
  unfold lookup.sends sentOn
  by_cases hj : j >= S
  · have hn : ¬ (j.val < S.val) := by scalar_tac
    refine ⟨0#u32, by simp [hj], ?_⟩
    have h1 : p.tcp_sends.val.length = S.val := p.tcp_sends.property
    have h2 : p.udp_sends.val.length = S.val := p.udp_sends.property
    cases tcp <;> simp [List.getD, List.getElem?_eq_none_iff.mpr (by omega : p.tcp_sends.val.length ≤ j.val),
      List.getElem?_eq_none_iff.mpr (by omega : p.udp_sends.val.length ≤ j.val)]
  · have hlt : j.val < S.val := by scalar_tac
    have h1 : j.val < p.tcp_sends.val.length := by rw [p.tcp_sends.property]; exact hlt
    have h2 : j.val < p.udp_sends.val.length := by rw [p.udp_sends.property]; exact hlt
    cases tcp
    · exact ⟨p.udp_sends.val[j.val]'h2, by simp [hj, Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem h2], by simp [List.getD, List.getElem?_eq_getElem h2]⟩
    · exact ⟨p.tcp_sends.val[j.val]'h1, by simp [hj, Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem h1], by simp [List.getD, List.getElem?_eq_getElem h1]⟩

/-- RFC 1035 7.1 (`eligibleServers`): server `j` is not removed and was sent
to fewer than `retry` times on the row's transport. -/
theorem eligible_spec {S A : Std.Usize} (p : Pending S A) (j : Std.Usize) (retry : Std.U32) :
    lookup.eligible p j retry =
      ok (decide (¬ (j.val < 64 ∧ p.removed.val / 2 ^ j.val % 2 = 1) ∧
        sentOn p j p.tcp < retry.val)) := by
  unfold lookup.eligible
  rw [removed_spec, bind_ok]
  by_cases hr : j.val < 64 ∧ p.removed.val / 2 ^ j.val % 2 = 1
  · simp [hr]
  · obtain ⟨v, hv, hvv⟩ := sends_spec p j p.tcp
    simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, hv, bind_ok, not_false_eq_true,
      true_and]
    rw [← hvv]
    congr 1

/-- The server a TCP retry waits for (`retryTcp`, board ruling (ii)): the one
that truncated while it is eligible over TCP, otherwise none. -/
def tcpPref {S A : Std.Usize} (p : Pending S A) (server : Std.Usize) (retry : Std.U32) : Option Std.U8 :=
  if ¬ (server.val < 64 ∧ p.removed.val / 2 ^ server.val % 2 = 1) ∧ sentOn p server true < retry.val
  then some (UScalar.cast .U8 server) else none

/-- `retryTcp`, unfolded: after `restart`, the row goes over TCP and waits for
`tcpPref`, and one unit of work is spent. -/
theorem retry_tcp_eq {L S A C Q P X : Std.Usize} (self : Dns L S A C Q P X) (slot server : Std.Usize)
    (hslot : slot.val < L.val) :
    retry.Dns.retry_tcp self slot server = (do
      let self1 ← retry.Dns.restart self slot
      retry.Dns.spend { self1 with lookups := { self1.lookups with
        rows := Aeneas.Std.Array.set self1.lookups.rows slot
          { (self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot)) with
            tcp := true,
            preferred := tcpPref (self1.lookups.rows.val[slot.val]'(by
              rw [self1.lookups.rows.property]; exact hslot)) server self1.config.retry_limit } } }
        slot) := by
  unfold retry.Dns.retry_tcp
  congr 1
  funext self1
  · have hm : Array.index_usize self1.lookups.rows slot =
        ok (self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [self1.lookups.rows.property]; exact hslot)]
    simp only [Array.index_mut_usize, hm, bind_ok, bind_tc_ok]
    change (do
      let keep ← lookup.eligible { (self1.lookups.rows.val[slot.val]'(by
        rw [self1.lookups.rows.property]; exact hslot)) with tcp := true } server self1.config.retry_limit
      let o ← (if keep then (do let i ← lift (UScalar.cast .U8 server); ok (some i)) else ok none)
      retry.Dns.spend { self1 with lookups := { self1.lookups with
        rows := Aeneas.Std.Array.set self1.lookups.rows slot
          { (self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot)) with
            tcp := true, preferred := o } } } slot) = _
    simp only [eligible_spec, bind_tc_ok]
    split
    · rename_i hk
      have hp : tcpPref (self1.lookups.rows.val[slot.val]'(by
          rw [self1.lookups.rows.property]; exact hslot)) server self1.config.retry_limit =
          some (UScalar.cast .U8 server) := by
        unfold tcpPref; exact ite_eq_left_of_eq_true _ _ (eq_true (of_decide_eq_true hk))
      rw [hp]; simp [lift]
      try rfl
    · rename_i hk
      have hp : tcpPref (self1.lookups.rows.val[slot.val]'(by
          rw [self1.lookups.rows.property]; exact hslot)) server self1.config.retry_limit = none := by
        unfold tcpPref
        exact ite_eq_right_of_eq_false _ _ (eq_false (of_decide_eq_false (Bool.of_not_eq_true hk)))
      rw [hp]; simp

/-- RFC 2181 9 and RFC 7766 5: after a truncated UDP reply `r` (`r.header.tc = true`,
`replyLimit < Dns.tcpMessageLimit`), `retry::Dns::retry_tcp` switches the lookup in
`slot` to TCP (`row.tcp = true`), clearing in-flight UDP attempts and scheduling an
immediate retry (`next = self.now`) on a TCP channel whose limit (`Dns.tcpMessageLimit`)
satisfies `Dns.TcReplyHandling`. -/
theorem retry_tcp_rfc {L S A C Q P X : Std.Usize}
    (self : Dns L S A C Q P X) (slot server : Std.Usize)
    (self1 : Dns L S A C Q P X)
    (r : Dns.Message) (replyLimit : Nat)
    (hslot_lt : slot.val < L.val)
    (hclear : tick.Dns.clear_queries self slot = ok self1)
    (hrem_pos : 0 < (self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot_lt)).remaining.val)
    (hcred : 2 ≤ self1.client_credits.val)
    (hlim : replyLimit < Dns.tcpMessageLimit) :
    ∃ self', retry.Dns.retry_tcp self slot server = ok self' ∧
      (self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt)).tcp = true ∧
      (self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt)).attempt_count = 0#usize ∧
      (self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt)).next = self1.now ∧
      Dns.TcReplyHandling r replyLimit false
        (if (self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt)).tcp then
          some Dns.tcpMessageLimit else none) := by
  have hmut : ∀ (arr : Array (Pending S A) L),
      Array.index_mut_usize arr slot =
        ok (arr.val[slot.val]'(by rw [arr.property]; exact hslot_lt),
          fun v => Aeneas.Std.Array.set arr slot v) := by
    intro arr
    simp [Array.index_mut_usize, Array.index_usize, Slice.index_usize,
      List.getElem?_eq_getElem (by rw [arr.property]; exact hslot_lt)]
  set row0 := self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot_lt)
  set row1 : Pending S A := { row0 with attempt_count := 0#usize, next := self1.now }
  set arr1 := Aeneas.Std.Array.set self1.lookups.rows slot row1
  have harr1_get : arr1.val[slot.val]'(by rw [arr1.property]; exact hslot_lt) = row1 := by
    simp [arr1, Aeneas.Std.Array.set_val_eq, List.getElem_set_self]
  set row2 : Pending S A := { row1 with tcp := true, preferred := tcpPref row1 server self1.config.retry_limit }
  set arr2 := Aeneas.Std.Array.set arr1 slot row2
  have harr2_get : arr2.val[slot.val]'(by rw [arr2.property]; exact hslot_lt) = row2 := by
    simp [arr2, Aeneas.Std.Array.set_val_eq, List.getElem_set_self]
  have hgt0 : row2.remaining > 0#u32 := by
    change row0.remaining > 0#u32; scalar_tac
  obtain ⟨rem1, hrem1, -⟩ := ok_of_spec (UScalar.sub_spec (x := row2.remaining) (y := 1#u32) (by scalar_tac))
  obtain ⟨cred1, hcred1, -⟩ := ok_of_spec (UScalar.sub_spec (x := self1.client_credits) (y := 2#u64) (by scalar_tac))
  set row3 : Pending S A := { row2 with remaining := rem1 }
  set arr3 := Aeneas.Std.Array.set arr2 slot row3
  have harr3_get : arr3.val[slot.val]'(by rw [arr3.property]; exact hslot_lt) = row3 := by
    simp [arr3, Aeneas.Std.Array.set_val_eq, List.getElem_set_self]
  have hrestart : retry.Dns.restart self slot =
      ok { self1 with lookups := { self1.lookups with rows := arr1 } } := by
    unfold retry.Dns.restart
    rw [hclear, bind_ok, hmut self1.lookups.rows, bind_ok]
    rfl
  have hspend : retry.Dns.spend { self1 with lookups := { self1.lookups with rows := arr2 } } slot =
      ok { self1 with client_credits := cred1, lookups := { self1.lookups with rows := arr3 } } := by
    unfold retry.Dns.spend
    rw [hmut arr2, bind_ok]
    change (if (arr2.val[slot.val]'(by rw [arr2.property]; exact hslot_lt)).remaining > 0#u32 then do
        let i ← (arr2.val[slot.val]'(by rw [arr2.property]; exact hslot_lt)).remaining - 1#u32
        let i1 ← self1.client_credits - 2#u64
        let a := Aeneas.Std.Array.set arr2 slot
          { (arr2.val[slot.val]'(by rw [arr2.property]; exact hslot_lt)) with remaining := i }
        ok { self1 with client_credits := i1, lookups := { self1.lookups with rows := a } }
      else _) = _
    simp only [harr2_get, hgt0, ↓reduceIte, hrem1, hcred1, bind_ok, bind_tc_ok]
    rfl
  refine ⟨{ self1 with client_credits := cred1, lookups := { self1.lookups with rows := arr3 } }, ?_, ?_, ?_, ?_, ?_⟩
  · rw [retry_tcp_eq self slot server hslot_lt, hrestart, bind_ok]
    simp only [harr1_get]
    exact hspend
  · simp [harr3_get, row3, row2]
  · simp [harr3_get, row3, row2, row1]
  · simp [harr3_get, row3, row2, row1]
  · simp only [harr3_get, row3, row2, ↓reduceIte]
    exact ⟨Nat.le_of_lt hlim, fun n hn => by cases hn; exact le_refl _,
      fun _ => ⟨rfl, fun _ => ⟨Dns.tcpMessageLimit, rfl, hlim⟩⟩⟩

end DnsEngineRetry
