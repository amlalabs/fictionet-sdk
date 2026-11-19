import DnsEngineRust.Udp

/-! # Tick, the UDP path: the retry delay

`route_delay_spec`: the delay `Dns::route_delay` arms for a UDP send is a
`RetryDelay` (RFC 1035 section 7.2): the newest remembered RTT of the
local address and server (`predicted_spec`), or `noHistory`, raised by
half, rounded up, and no less than `udpMinimum` (`udp_delay_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- A `findSome?` that keeps the first row passing `p` is that row's value. -/
theorem findSome?_first {β γ : Type} (p : β → Bool) (f : β → Option γ) (g : β → γ)
    (hf : ∀ x, f x = if p x then some (g x) else none) :
    ∀ (l : List β), l.findSome? f =
      if h : l.findIdx p < l.length then some (g (l[l.findIdx p]'h)) else none
  | [] => by simp
  | x :: xs => by
    rw [List.findSome?_cons, hf x, List.findIdx_cons]
    cases hx : p x with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false, List.length_cons]
      rw [findSome?_first p f g hf xs]
      by_cases hlt : xs.findIdx p < xs.length
      · simp [hlt]
      · simp [hlt]

theorem rttFor_test (lo re : Endpoint) (row : Rtt) :
    rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt.test { «local» := lo, remote := re } row =
      ok (decide (addrView row.local = addrView lo ∧ epView row.remote = epView re)) := by
  unfold rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt.test Rtt.is_for
  rw [same_addr_spec]
  by_cases ha : addrView row.local = addrView lo
  · simp [ha, same_spec]
  · simp [ha]

theorem cast_u32_u64 (x : U32) : (UScalar.cast .U64 x).val = x.val := cast_u32 x

/-- The value the RTT cache remembers for local address `lo` and server
`re`: the first (newest) row with that key, as `RetryDelay` and
`recordRtt` read it. -/
def rttOld (rtts : List (Dns.Endpoint × Dns.Endpoint × Nat)) (lo re : Dns.Endpoint) : Option Nat :=
  rtts.findSome? fun (l, r, value) => if l.addr = lo.addr ∧ r = re then some value else none

/-- The test `RttFor` makes of a row, on the row's view. -/
def rttPick (lo re : Endpoint) (row : Rtt) : Bool :=
  decide (addrView row.local = addrView lo ∧ epView row.remote = epView re)

/-- The newest remembered RTT for a local address and a server, as the
spec's cache holds it, below the clock limit. -/
theorem remembered_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (lo re : Endpoint) :
    ∃ o : Option U64, rtt.Dns.remembered st lo re = ok o ∧
      o.map (·.val) = rttOld s.rtts (epView lo) (epView re) ∧
      ∀ v, o = some v → v.val < clockLimit := by
  have hok := h.rttsOk
  let p : Rtt → Bool := rttPick lo re
  have hfs : rttOld s.rtts (epView lo) (epView re) =
      if hx : (live st.rtts).findIdx p < (live st.rtts).length then
        some ((live st.rtts)[(live st.rtts).findIdx p]'hx).value.val else none := by
    rw [rttOld, h.rtts, List.findSome?_map]
    exact findSome?_first p _ (fun x => x.value.val) (fun x => by
      simp only [Function.comp, rttView, p, rttPick]
      simp only [decide_eq_true_eq]; rfl) _
  obtain ⟨r, hr, hrv⟩ := find_spec Rtt.Insts.CoreMarkerCopy rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt
    ({ «local» := lo, remote := re } : rtt.RttFor) p
    (rttFor_test lo re) st.rtts hok
  have hlen := hok.live_length
  unfold rtt.Dns.remembered
  rw [hr, bind_ok]
  by_cases hlt : r.val < st.rtts.count.val
  · have hlt' : r < st.rtts.count := by scalar_tac
    have hidx : (live st.rtts).findIdx p < (live st.rtts).length := by rw [← hrv, hlen]; exact hlt
    obtain ⟨i, hi, hiv⟩ := slot_spec Rtt.Insts.CoreMarkerCopy st.rtts hok r hlt
    have hrt : r.val < (liveSlots st.rtts).length := by rw [hok.liveSlots_length]; exact hlt
    have hord : r.val < st.rtts.order.val.length := by
      rw [array_length]; have := hok.count; omega
    have hsl : (liveSlots st.rtts)[r.val]'hrt = st.rtts.order.val[r.val]'hord := by
      simp [liveSlots]
    have hmem : st.rtts.order.val[r.val]'hord ∈ liveSlots st.rtts := hsl ▸ List.getElem_mem hrt
    have hbound := hok.mem_bound hmem
    have hiR : i.val < (1024#usize).val := by rw [hiv]; exact hbound
    have hiR' : i < RTT_ROWS := by unfold RTT_ROWS; scalar_tac
    have hrow : (live st.rtts)[r.val]? =
        some (st.rtts.rows.val[i.val]'(by rw [array_length]; exact hiR)) := by
      rw [live_getElem? hok, List.getElem?_eq_getElem hrt, Option.bind_some, hsl, ← hiv]
      exact List.getElem?_eq_getElem _
    have hrow' : (live st.rtts)[(live st.rtts).findIdx p]? =
        some (st.rtts.rows.val[i.val]'(by rw [array_length]; exact hiR)) := by
      rw [← hrv]; exact hrow
    have heq : (live st.rtts)[(live st.rtts).findIdx p]'hidx =
        st.rtts.rows.val[i.val]'(by rw [array_length]; exact hiR) :=
      (List.getElem?_eq_some_iff.mp hrow').2
    refine ⟨some (st.rtts.rows.val[i.val]'(by rw [array_length]; exact hiR)).value, ?_, ?_, ?_⟩
    · simp only [hlt', ↓reduceIte, hi, bind_ok, hiR', index_ok _ _ hiR]
    · rw [hfs]; simp only [hidx, ↓reduceDIte, Option.map_some, heq]
    · intro v hv
      cases hv
      rw [← heq]; exact h.rttValues _ (List.getElem_mem _)
  · have hnot : ¬ r < st.rtts.count := by scalar_tac
    have hidx : ¬ (live st.rtts).findIdx p < (live st.rtts).length := by
      rw [← hrv, hlen]; exact hlt
    refine ⟨none, by simp [hnot], ?_, by simp⟩
    rw [hfs]; simp only [hidx, ↓reduceDIte, Option.map_none]

/-- The prediction for a local address and a server: the newest RTT row
for them, or `noHistory`, as `RetryDelay` reads it. -/
theorem predicted_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (lo re : Endpoint) :
    ∃ v : U64, rtt.Dns.predicted st lo re = ok v ∧
      v.val = (s.rtts.findSome? fun (l, r, value) =>
        if l.addr = (epView lo).addr ∧ r = epView re then some value else none).getD
          cfg.noHistory ∧
      v.val < clockLimit := by
  obtain ⟨o, ho, hov, hob⟩ := remembered_spec h lo re
  have hold : (s.rtts.findSome? fun (l, r, value) =>
      if l.addr = (epView lo).addr ∧ r = epView re then some value else none) =
      o.map (·.val) := by rw [hov]; rfl
  rw [hold]
  unfold rtt.Dns.predicted
  rw [ho, bind_ok]
  cases o with
  | some v => exact ⟨v, rfl, rfl, hob v rfl⟩
  | none =>
    refine ⟨UScalar.cast .U64 st.config.no_history, rfl, ?_, ?_⟩
    · simp only [Option.map_none, Option.getD_none, cast_u32_u64, h.agrees.noHistory]
    · rw [cast_u32_u64]
      have : st.config.no_history.val < 2^32 := by scalar_tac
      unfold clockLimit; omega

/-- `Config::udp_delay` is the least timeout `TimeoutOk` allows. -/
theorem udp_delay_spec (c : Config P X) (pred : U64) (hp : pred.val < clockLimit) :
    ∃ d : U64, c.udp_delay pred = ok d ∧
      TimersSpec.Dns.TimeoutOk c.udp_minimum.val pred.val d.val ∧ d.val < 2^63 := by
  unfold Config.udp_delay
  have hpc : pred.val < 2^62 := hp
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (U64.add_spec (x := pred) (y := 1#u64)
    (by scalar_tac))
  obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (U64.div_spec i (y := 2#u64) (by simp))
  obtain ⟨w, hw, hwv⟩ := TableProofs.ok_of_spec (U64.add_spec (x := pred) (y := i1)
    (by simp at hiv hi1v; scalar_tac))
  simp only [hi, hi1, hw, bind_ok, lift]
  simp at hiv hi1v hwv
  have hm := cast_u32_u64 c.udp_minimum
  have hmb : c.udp_minimum.val < 2^32 := by scalar_tac
  by_cases hlt : w < UScalar.cast .U64 c.udp_minimum
  · refine ⟨UScalar.cast .U64 c.udp_minimum, by simp [hlt], ?_, ?_⟩
    · have : w.val < c.udp_minimum.val := by rw [← hm]; scalar_tac
      unfold TimersSpec.Dns.TimeoutOk
      rw [hm]; constructor <;> omega
    · rw [hm]; omega
  · refine ⟨w, by simp [hlt], ?_, ?_⟩
    · have : c.udp_minimum.val ≤ w.val := by rw [← hm]; scalar_tac
      unfold TimersSpec.Dns.TimeoutOk
      constructor <;> omega
    · omega

/-- The delay a UDP send arms is a `RetryDelay` for its route. -/
theorem route_delay_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (lo re : Endpoint) :
    ∃ d : U64, tick.Dns.route_delay st (.Udp lo re) = ok d ∧
      DnsEngine.RetryDelay cfg s.rtts (epView lo) (epView re) d.val ∧ d.val < 2^63 := by
  obtain ⟨v, hv, hvv, hvb⟩ := predicted_spec h lo re
  obtain ⟨d, hd, hdok, hdb⟩ := udp_delay_spec st.config v hvb
  refine ⟨d, by simp [tick.Dns.route_delay, hv, hd], ?_, hdb⟩
  unfold DnsEngine.RetryDelay
  rw [← hvv, ← h.agrees.udpMinimum]
  exact hdok

/-- Every lookup holds at most `workLimit` transmissions: they are sends
(`RowOk.attempts`) and the sends are at most `workLimit` (`RowOk.work`). -/
theorem Rel.attemptsWork {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) :
    ∀ q ∈ s.lookups, q.attempts.length ≤ cfg.workLimit := by
  intro q hq
  rw [h.lookups] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have hok := h.rows p hp
  have h1 := hok.attempts
  have h2 := hok.work
  rw [pendView_attempts, List.length_map, rowAttempts, List.length_take]
  omega

#print axioms Rel.attemptsWork
#print axioms remembered_spec
#print axioms predicted_spec
#print axioms udp_delay_spec
#print axioms route_delay_spec

end DnsEngineRust
