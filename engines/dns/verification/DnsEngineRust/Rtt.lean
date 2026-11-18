import DnsEngineRust.ServiceUdp

/-! # The RTT prediction cache: `recordRtt` (step 4)

`record_rtt_spec`: `Dns::record_rtt` for a live lookup and a route is the
spec's `recordRtt` of the lookup's view and the route's view (RFC 1035
sections 7.2 and 7.3), for every engine state related to a spec state. On
TCP nothing changes. On UDP the sample is the time since the lookup's one
transmission on the route (`soleSent`: the transmissions on the route are
counted across IDs, and none or several give no sample); it is averaged
with the newest remembered value for the local address and the server
(`rttOld`, whose key leaves out the local port); every row with that key
goes (`remove_all_spec`), the oldest row goes when the 1024 rows are still
full, and the new row goes first (`push_front_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

theorem saturating_sub_val (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat,
    Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have : x.bv.toNat - y.bv.toNat ≤ x.bv.toNat := Nat.sub_le _ _
  have : x.bv.toNat = x.val := rfl
  simp only [UScalarTy.numBits] at *
  omega

/-! ## The sample -/

/-- The send time `recordRtt` samples: the lookup's one transmission on
the route, or none when it has none or several there. -/
def soleSent (p : DnsEngine.Pending) (route : DnsEngine.Route) : Option Nat :=
  match p.attempts.filter (fun a => a.route == route) with
  | [a] => some a.sent
  | _ => none

/-- The value `recordRtt` keeps for a sample sent at `t`. -/
def rttMean (s : DnsEngine.State) (l r : Dns.Endpoint) (t : Nat) : Nat :=
  match rttOld s.rtts l r with
  | none => s.now - t
  | some v => (v + (s.now - t)) / 2

/-- The rows `recordRtt` keeps with a new value for `l`'s address and `r`. -/
def rttRows (s : DnsEngine.State) (l r : Dns.Endpoint) (v : Nat) :
    List (Dns.Endpoint × Dns.Endpoint × Nat) :=
  (l, r, v) :: (Admission.eraseKey DnsEngine.rttKey (l.addr, r) s.rtts).take 1023

theorem recordRtt_tcp (s : DnsEngine.State) (p : DnsEngine.Pending) (k : Nat) :
    DnsEngine.recordRtt s p (.tcp k) = s := rfl

theorem recordRtt_udp (s : DnsEngine.State) (p : DnsEngine.Pending) (l r : Dns.Endpoint) :
    DnsEngine.recordRtt s p (.udp l r) =
      match soleSent p (.udp l r) with
      | none => s
      | some t => { s with rtts := rttRows s l r (rttMean s l r t) } := by
  unfold DnsEngine.recordRtt soleSent rttRows rttMean rttOld
  dsimp only
  generalize p.attempts.filter (fun a => a.route == DnsEngine.Route.udp l r) = F
  generalize s.rtts.findSome? (fun x => match x with
    | (a, b, v) => if a.addr = l.addr ∧ b = r then some v else none) = O
  rcases F with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> cases O <;> rfl

/-- One transmission counted: `tally` adds one and keeps its send time when
it is on the route. -/
theorem tally_spec (found : Usize) (sent : U64) (row : Attempt) (route : Route)
    (hf : found.val + 1 ≤ Usize.max) :
    ∃ f s', rtt.tally found sent row route = ok (f, s') ∧
      (routeView row.route = routeView route → f.val = found.val + 1 ∧ s' = row.sent) ∧
      (routeView row.route ≠ routeView route → f = found ∧ s' = sent) := by
  unfold rtt.tally
  rw [route_same_spec]
  by_cases he : routeView row.route = routeView route
  · obtain ⟨f, hadd, hv⟩ := add_one_ok found hf
    refine ⟨f, row.sent, by simp [he, hadd], fun _ => ⟨hv, rfl⟩, fun hne => absurd he hne⟩
  · exact ⟨found, sent, by simp [he], fun he' => absurd he' he, fun _ => ⟨rfl, rfl⟩⟩

/-- The transmissions of a row on a route. -/
def onRoute (route : Route) (a : Attempt) : Bool := decide (routeView a.route = routeView route)

theorem sole_send_loop_spec (p : Pending S A) (route : Route) (hA : p.attempt_count.val ≤ A.val) :
    ∀ (n : Nat) (found : Usize) (sent : U64) (at' : Usize), p.attempt_count.val - at'.val = n →
      at'.val ≤ p.attempt_count.val →
      found.val = (((rowAttempts p).take at'.val).filter (onRoute route)).length →
      (∀ a, (((rowAttempts p).take at'.val).filter (onRoute route)).getLast? = some a →
        sent = a.sent) →
      ∃ f s', rtt.sole_send_loop p route found sent at' = ok (f, s') ∧
        f.val = ((rowAttempts p).filter (onRoute route)).length ∧
        (∀ a, ((rowAttempts p).filter (onRoute route)).getLast? = some a → s' = a.sent) := by
  have hlen : (rowAttempts p).length = p.attempt_count.val := by
    simp only [rowAttempts, List.length_take, array_length]; omega
  intro n
  induction n with
  | zero =>
    intro found sent at' hn hle hf hs
    have hnot : ¬ at' < p.attempt_count := by scalar_tac
    have htake : (rowAttempts p).take at'.val = rowAttempts p := List.take_of_length_le (by omega)
    rw [htake] at hf hs
    exact ⟨found, sent, by rw [rtt.sole_send_loop]; simp [hnot], hf, hs⟩
  | succ n ih =>
    intro found sent at' hn hle hf hs
    have hlt : at' < p.attempt_count := by scalar_tac
    have hltv : at'.val < p.attempt_count.val := by omega
    have hA' : at'.val < A.val := by omega
    have hrl : at'.val < (rowAttempts p).length := by rw [hlen]; exact hltv
    have hrow : (rowAttempts p)[at'.val]'hrl = p.attempts.val[at'.val]'(by
        rw [array_length]; exact hA') := by simp [rowAttempts]
    have htake : (rowAttempts p).take (at'.val + 1) =
        (rowAttempts p).take at'.val ++ [p.attempts.val[at'.val]'(by rw [array_length]; exact hA')] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hrl, hrow]
      rfl
    have hflen : (((rowAttempts p).take at'.val).filter (onRoute route)).length ≤ at'.val := by
      have := List.length_filter_le (onRoute route) ((rowAttempts p).take at'.val)
      simp only [List.length_take] at this; omega
    have hcount : p.attempt_count.val ≤ Usize.max := by scalar_tac
    obtain ⟨f, s1, htally, hon, hoff⟩ := tally_spec found sent
      (p.attempts.val[at'.val]'(by rw [array_length]; exact hA')) route (by omega)
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    obtain ⟨f', s', run, hf', hs'⟩ := ih f s1 at1 (by omega) (by omega) (by
      rw [hv, htake, List.filter_append]
      by_cases he : routeView (p.attempts.val[at'.val]'(by rw [array_length]; exact hA')).route =
          routeView route
      · rw [(hon he).1, List.length_append, ← hf]
        simp [onRoute, he]
      · rw [(hoff he).1, List.length_append, ← hf]
        simp [onRoute, he]) (by
      rw [hv, htake, List.filter_append]
      intro a ha
      by_cases he : routeView (p.attempts.val[at'.val]'(by rw [array_length]; exact hA')).route =
          routeView route
      · rw [(hon he).2]
        simp [onRoute, he] at ha
        rw [ha]
      · rw [(hoff he).2]
        simp only [onRoute, he, decide_false, List.filter_cons_of_neg, List.filter_nil,
          List.append_nil, Bool.false_eq_true, not_false_eq_true] at ha
        exact hs a ha)
    refine ⟨f', s', ?_, hf', hs'⟩
    rw [rtt.sole_send_loop]
    simp only [hlt, ↓reduceIte, index_ok _ _ hA', bind_ok, htally, hadd]
    exact run

/-- The spec's filter of a lookup's transmissions on a route is the row's
filter by `onRoute`, viewed. -/
theorem filter_route_view (p : Pending S A) (route : Route) :
    (pendView p).attempts.filter (fun a => a.route == routeView route) =
      ((rowAttempts p).filter (onRoute route)).map (attemptView (currentView p)) := by
  rw [pendView_attempts, List.filter_map]
  congr 1

/-- `sole_send` is the spec's sample: the send time of the lookup's one
transmission on the route, or none. -/
theorem sole_send_spec (p : Pending S A) (route : Route) (hA : p.attempt_count.val ≤ A.val) :
    ∃ o, rtt.sole_send p route = ok o ∧ o.map (·.val) = soleSent (pendView p) (routeView route) := by
  obtain ⟨f, s', run, hf, hs⟩ := sole_send_loop_spec p route hA (p.attempt_count.val - 0) 0#usize
    0#u64 0#usize (by simp) (by simp) (by simp) (by simp)
  unfold rtt.sole_send soleSent
  rw [run, bind_ok, filter_route_view]
  rcases hl : (rowAttempts p).filter (onRoute route) with _ | ⟨a, _ | ⟨b, t⟩⟩
  · rw [hl] at hf
    have : ¬ f = 1#usize := fun e => by rw [e] at hf; simp at hf
    exact ⟨none, by simp [this], rfl⟩
  · rw [hl] at hf hs
    have hf1 : f = 1#usize := UScalar.eq_of_val_eq (by rw [hf]; rfl)
    have := hs a (by simp)
    exact ⟨some s', by simp [hf1], by simp [this, attemptView]⟩
  · rw [hl] at hf
    have : ¬ f = 1#usize := fun e => by rw [e] at hf; simp at hf
    exact ⟨none, by simp [this], rfl⟩

/-- `rtt_mean` for the live lookup in slot `slot`: the value `recordRtt`
keeps, when the lookup has one transmission on the route; it stays below
the clock limit. -/
theorem rtt_mean_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (slot : Usize) (hslotL : slot.val < L.val) {p : Pending S A}
    (hpe : st.lookups.rows.val[slot.val]'(by rw [array_length]; exact hslotL) = p)
    (hp : p ∈ live st.lookups) (lo re : Endpoint) :
    ∃ o : Option U64, rtt.Dns.rtt_mean st slot (.Udp lo re) lo re = ok o ∧
      o.map (·.val) = (soleSent (pendView p) (.udp (epView lo) (epView re))).map
        (rttMean s (epView lo) (epView re)) ∧
      ∀ v, o = some v → v.val < clockLimit := by
  have hA := h.attemptsBound p hp
  have hnot : ¬ slot >= L := by scalar_tac
  obtain ⟨o, hso, hov⟩ := sole_send_spec p (.Udp lo re) hA
  obtain ⟨old, hold, holdv, holdb⟩ := remembered_spec h lo re
  have hroute : routeView (.Udp lo re) = .udp (epView lo) (epView re) := rfl
  rw [hroute] at hov
  unfold rtt.Dns.rtt_mean
  simp only [hnot, ↓reduceIte, index_ok _ _ hslotL, hpe, bind_ok, hso, lift, hold]
  cases o with
  | none =>
    refine ⟨none, by simp, ?_, by simp⟩
    rw [← hov]; rfl
  | some sent =>
    have hsample := saturating_sub_val st.now sent
    have hclock := h.clock
    have hnow := h.now
    simp only [bind_ok]
    cases old with
    | none =>
      refine ⟨some (core.num.U64.saturating_sub st.now sent), by simp, ?_, ?_⟩
      · rw [← hov]
        simp only [Option.map_some, rttMean]
        rw [← holdv]
        simp [hsample, hnow]
      · intro v hv
        cases hv
        rw [hsample]; omega
    | some v =>
      have hvb := holdb v rfl
      obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (U64.add_spec (x := v)
        (y := core.num.U64.saturating_sub st.now sent) (by rw [hsample]; unfold clockLimit at *; scalar_tac))
      obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (U64.div_spec i (y := 2#u64) (by simp))
      simp only [hi, hi1, bind_ok]
      refine ⟨some i1, rfl, ?_, ?_⟩
      · rw [← hov]
        simp only [Option.map_some, rttMean]
        rw [← holdv]
        simp only [Option.map_some, Option.some.injEq]
        simp at hiv hi1v
        rw [hi1v, hiv, hsample, hnow]
      · intro w hw
        cases hw
        simp at hiv hi1v
        rw [hi1v, hiv, hsample]
        unfold clockLimit at *
        omega

/-! ## The rows -/

/-- An engine whose RTT cache is replaced by a well-formed one with values
below the clock limit stands for the spec state with that cache. -/
theorem Rel.with_rtts {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (r : slots.Slots Rtt 1024#usize) (hok : SlotsOk r) (hv : ∀ x ∈ live r, x.value.val < clockLimit) :
    Rel cfg { st with rtts := r } { s with rtts := (live r).map rttView } :=
  { h with rttsOk := hok, rtts := rfl, rttValues := hv }

theorem rtt_rows_val : RTT_ROWS.val = 1024 := by unfold RTT_ROWS; rfl

/-- Erasing the key of `lo`'s address and `re` from the viewed rows is
keeping the rows `RttFor` does not pick. -/
theorem eraseKey_view (rows : List Rtt) (lo re : Endpoint) :
    Admission.eraseKey DnsEngine.rttKey ((epView lo).addr, epView re) (rows.map rttView) =
      (rows.filter (fun x => !rttPick lo re x)).map rttView := by
  unfold Admission.eraseKey
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  have key : DnsEngine.rttKey (rttView x) = (addrView x.local, epView x.remote) := rfl
  have hlo : (epView lo).addr = addrView lo := rfl
  simp only [Function.comp, key, hlo, rttPick]
  by_cases h1 : addrView x.local = addrView lo <;> by_cases h2 : epView x.remote = epView re <;>
    simp [h1, h2, bne_iff_ne, Prod.mk.injEq]

/-- `remember`: the rows with the pair's key go, the oldest row goes when
the cache is still full, and the new row goes first. -/
theorem remember_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (lo re : Endpoint) (v : U64) (hv : v.val < clockLimit) :
    ∃ st', rtt.Dns.remember st lo re v = ok st' ∧
      Rel cfg st' { s with rtts := rttRows s (epView lo) (epView re) v.val } := by
  have hok := h.rttsOk
  obtain ⟨r1, hrem, hok1, -, hlive1⟩ := remove_all_spec Rtt.Insts.CoreMarkerCopy
    rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt ({ «local» := lo, remote := re } : rtt.RttFor)
    (rttPick lo re) (rttFor_test lo re) st.rtts hok
  have hc1 : r1.count.val ≤ 1024 := by have := hok1.count; simpa using this
  have hl1 := hok1.live_length
  -- The cache after the oldest row goes, when it is still full.
  obtain ⟨r2, hstep, hok2, hc2, hlive2⟩ : ∃ r2 : slots.Slots Rtt 1024#usize,
      (if r1.count >= RTT_ROWS then do
        let i ← RTT_ROWS - 1#usize
        slots.Slots.remove_at Rtt.Insts.CoreMarkerCopy r1 i
      else ok r1) = ok r2 ∧ SlotsOk r2 ∧ r2.count.val < 1024 ∧ live r2 = (live r1).take 1023 := by
    by_cases hfull : r1.count.val ≥ 1024
    · have hfull' : r1.count >= RTT_ROWS := by
        have : RTT_ROWS.val = 1024 := rtt_rows_val
        scalar_tac
      obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := RTT_ROWS) (y := 1#usize)
        (by rw [rtt_rows_val]; simp))
      have hiv' : i.val = 1023 := by simp [rtt_rows_val] at hiv; omega
      obtain ⟨r2, hr2, hok2, -, hc2, -, hlive2⟩ := remove_at_spec Rtt.Insts.CoreMarkerCopy r1 hok1 i
        (by omega)
      refine ⟨r2, by simp [hfull', hi, hr2], hok2, by omega, ?_⟩
      rw [hlive2, hiv', List.eraseIdx_eq_take_drop_succ,
        List.drop_eq_nil_of_le (by rw [hl1]; omega), List.append_nil]
    · have hnot : ¬ r1.count >= RTT_ROWS := by
        have : RTT_ROWS.val = 1024 := rtt_rows_val
        scalar_tac
      refine ⟨r1, by simp [hnot], hok1, by omega, ?_⟩
      rw [List.take_of_length_le (by rw [hl1]; omega)]
  obtain ⟨r3, hpush, hok3, -, hlive3⟩ := push_front_spec Rtt.Insts.CoreMarkerCopy r2 hok2
    (by simpa using hc2) ({ «local» := lo, remote := re, value := v } : Rtt)
  refine ⟨{ st with rtts := r3 }, ?_, ?_⟩
  · unfold rtt.Dns.remember
    simp only [hrem, bind_ok, hstep, hpush]
  · have hvals : ∀ x ∈ live r3, x.value.val < clockLimit := by
      intro x hx
      rw [hlive3, hlive2, hlive1] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact h.rttValues x (List.mem_of_mem_filter (List.mem_of_mem_take hx))
    have hrel := h.with_rtts r3 hok3 hvals
    have hview : (live r3).map rttView = rttRows s (epView lo) (epView re) v.val := by
      rw [hlive3, hlive2, hlive1, rttRows, h.rtts, eraseKey_view, List.map_cons, List.map_take]
      rfl
    rw [hview] at hrel
    exact hrel

/-! ## `record_rtt` -/

/-- `Dns::record_rtt` for the live lookup at position `at` (slot `slot`)
and a reply route is the spec's `recordRtt` (RFC 1035 sections 7.2 and
7.3): only the RTT cache changes, and only for a UDP route on which the
lookup has exactly one transmission. -/
theorem record_rtt_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p) (route : Route) :
    ∃ st', rtt.Dns.record_rtt st slot route = ok st' ∧
      Rel cfg st' (DnsEngine.recordRtt s (pendView p) (routeView route)) := by
  obtain ⟨hslotL, hpe, -, -, -⟩ := row_at h at' hat slot hslot hp
  have hplive : p ∈ live st.lookups := List.mem_of_getElem? hp
  cases route with
  | Tcp k =>
    exact ⟨st, by simp [rtt.Dns.record_rtt], by rw [routeView, recordRtt_tcp]; exact h⟩
  | Udp lo re =>
    obtain ⟨o, hmean, hov, hob⟩ := rtt_mean_spec h slot hslotL hpe hplive lo re
    rw [routeView, recordRtt_udp]
    unfold rtt.Dns.record_rtt
    simp only [hmean, bind_ok]
    cases ht : soleSent (pendView p) (.udp (epView lo) (epView re)) with
    | none =>
      rw [ht] at hov
      cases o with
      | none => exact ⟨st, rfl, h⟩
      | some _ => simp at hov
    | some t =>
      rw [ht] at hov
      cases o with
      | none => simp at hov
      | some m =>
        simp only [Option.map_some, Option.some.injEq] at hov
        obtain ⟨st', hrun, hrel⟩ := remember_spec h lo re m (hob m rfl)
        rw [hov] at hrel
        exact ⟨st', hrun, hrel⟩

end DnsEngineRust

#print axioms DnsEngineRust.saturating_sub_val
#print axioms DnsEngineRust.recordRtt_udp
#print axioms DnsEngineRust.sole_send_spec
#print axioms DnsEngineRust.rtt_mean_spec
#print axioms DnsEngineRust.remember_spec
#print axioms DnsEngineRust.record_rtt_spec
#print axioms DnsEngineRust.find_from_spec
#print axioms DnsEngineRust.remove_all_spec
#print axioms DnsEngineRust.push_front_spec
