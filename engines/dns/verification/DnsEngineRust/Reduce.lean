import DnsEngineRust.ServiceTcp

/-! # The EDNS size fallback: `Input::ReduceUdp`

RFC 6891 section 6.2.5: the driver asks a lookup to offer a smaller UDP
payload size. The spec's `Transition.reduceUdp` rewrites the lookup's row
(`udpSize`, one unit of work less) where `ReduceAllowed` holds, and
`InputBelow` supplies `ReduceAllowed`.

* `reduce_allowed_spec`: `lookup::reduce_allowed` decides `RowReducible`,
  the per-row part of `ReduceAllowed`.
* `reduce_row_spec`: `Dns::reduce_row` is the row rewrite, with the two
  credits of the unit of work (`pendingCredits`).
* `reduceUdp_step`: under `ReduceAllowed`, `Dns::step` takes the input and
  makes the spec's transition.
* `reduceUdp_refused`: where `ReduceAllowed` fails (outside the inputs the
  layers below supply), the engine changes nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- The part of `ReduceAllowed` about one row at time `now`. -/
def RowReducible (cfg : DnsEngine.Config) (now : Nat) (p : DnsEngine.Pending)
    (size : Fin (2^16)) : Prop :=
  p.edns = true ∧ p.attempts ≠ [] ∧ p.next ≤ now ∧ 512 ≤ size.val ∧ size.val < p.udpSize.val ∧
    (size.val < 1280 → cfg.udpReceive.val < 1280 ∨ p.middleSizeTried = true)

instance (cfg : DnsEngine.Config) (now : Nat) (p : DnsEngine.Pending) (size : Fin (2^16)) :
    Decidable (RowReducible cfg now p size) := by
  unfold RowReducible; infer_instance

theorem reduceAllowed_iff (cfg : DnsEngine.Config) (s : DnsEngine.State) (handle : Nat)
    (size : Fin (2^16)) :
    DnsEngine.Interface.ReduceAllowed cfg s handle size ↔
      ∃ p ∈ s.lookups, p.request.handle = handle ∧ RowReducible cfg s.now p size := by
  unfold DnsEngine.Interface.ReduceAllowed RowReducible
  constructor
  · rintro ⟨p, hp, hh, h1, h2, h3, h4, h5, h6⟩
    exact ⟨p, hp, hh, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨p, hp, hh, h1, h2, h3, h4, h5, h6⟩
    exact ⟨p, hp, hh, h1, h2, h3, h4, h5, h6⟩

/-- `lookup::reduce_allowed` decides `RowReducible` for the row, with
`receive` the configured `udpReceive`. -/
theorem reduce_allowed_spec (p : Pending S A) (now : U64) (size receive : U16)
    (hA : 0 < A.val) (hrecv : receive.val = cfg.udpReceive.val) :
    lookup.reduce_allowed p now size receive =
      ok (decide (RowReducible cfg now.val (pendView p) (fin16 size))) := by
  have hl : p.attempts.val ≠ [] := by
    intro he
    have := array_length p.attempts
    rw [he] at this
    simp at this
    omega
  unfold lookup.reduce_allowed RowReducible
  simp only [ok.injEq]
  rw [Bool.eq_iff_iff]
  simp only [pendView, fin16, ne_eq, List.map_eq_nil_iff, List.take_eq_nil_iff, hl, or_false,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hrecv]
  have h1 : (0#usize < p.attempt_count) ↔ ¬ p.attempt_count.val = 0 := by
    constructor <;> intro hh <;> scalar_tac
  have h2 : (p.next ≤ now) ↔ p.next.val ≤ now.val := by scalar_tac
  have h3 : (512#u16 ≤ size) ↔ 512 ≤ size.val := by scalar_tac
  have h4 : (size < p.udp_size) ↔ size.val < p.udp_size.val := by scalar_tac
  have h5 : (1280#u16 ≤ size) ↔ 1280 ≤ size.val := by scalar_tac
  have h6 : (receive < 1280#u16) ↔ receive.val < 1280 := by scalar_tac
  simp only [gt_iff_lt, ge_iff_le, h1, h2, h3, h4, h5, h6, ← hrecv]
  have hmid : ((1280 ≤ size.val ∨ receive.val < 1280) ∨ p.middle_size_tried = true) ↔
      (size.val < 1280 → receive.val < 1280 ∨ p.middle_size_tried = true) := by
    constructor
    · intro hm hlt
      rcases hm with hm | hm
      · rcases hm with hm | hm
        · exact absurd hlt (Nat.not_lt.mpr hm)
        · exact Or.inl hm
      · exact Or.inr hm
    · intro hm
      by_cases hlt : size.val < 1280
      · rcases hm hlt with hm | hm
        · exact Or.inl (Or.inr hm)
        · exact Or.inr hm
      · exact Or.inl (Or.inl (Nat.not_lt.mp hlt))
  rw [hmid]
  constructor
  · rintro ⟨⟨⟨⟨he, ha⟩, hn⟩, hs1, hs2⟩, hm⟩
    exact ⟨he, ha, hn, hs1, hs2, hm⟩
  · rintro ⟨he, ha, hn, hs1, hs2, hm⟩
    exact ⟨⟨⟨⟨he, ha⟩, hn⟩, hs1, hs2⟩, hm⟩

/-- The row the spec's `reduceUdp` writes. -/
def reducedRow (p : DnsEngine.Pending) (size : Fin (2^16)) : DnsEngine.Pending :=
  { p with udpSize := size, remaining := p.remaining - 1 }

/-- `Dns::reduce_row` for the live lookup at position `at` (slot `slot`):
the row offers `size` and has one unit of work less, and the lookups change
at that position only. -/
theorem reduce_row_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p) (size : U16) :
    ∃ st', Dns.reduce_row st slot size = ok st' ∧
      Rel cfg st' { s with lookups := s.lookups.set at'.val (reducedRow (pendView p) (fin16 size)) } := by
  have hlo := h.lookupsOk
  have hplive : p ∈ live st.lookups := List.mem_of_getElem? hp
  have hrow := h.rows p hplive
  obtain ⟨hslotL, hpe, hrowp, hlen, hsp⟩ := row_at h at' hat slot hslot hp
  have hrem : (pendView p).remaining = p.remaining.val := rfl
  have hpc : DnsEngine.pendingCredits (pendView p) ≤ st.client_credits.val := by
    rw [h.credits]
    exact pending_le_credits s.lookups _ (by rw [← hsp]; exact List.getElem_mem hlen)
  let R := reducedRow (pendView p) (fin16 size)
  -- The new remaining work and credits, in both branches.
  obtain ⟨r', c', hrun, hr', hc'⟩ : ∃ (r' : U32) (c' : U64),
      Dns.reduce_row st slot size = ok { st with
        client_credits := c'
        lookups := { st.lookups with
          rows := st.lookups.rows.set slot { p with udp_size := size, remaining := r' } } } ∧
      r'.val = p.remaining.val - 1 ∧
      c'.val + DnsEngine.pendingCredits (pendView p) =
        st.client_credits.val + DnsEngine.pendingCredits R := by
    by_cases hpos : 0 < p.remaining.val
    · obtain ⟨r', hr', hr'v⟩ := TableProofs.ok_of_spec (U32.sub_spec (x := p.remaining)
        (y := 1#u32) (by scalar_tac))
      have hcr : 3 ≤ st.client_credits.val := by
        unfold DnsEngine.pendingCredits at hpc; rw [hrem] at hpc; omega
      obtain ⟨c', hc', hc'v⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := st.client_credits)
        (y := 2#u64) (by scalar_tac))
      have hr'v' : r'.val = p.remaining.val - 1 := by simp at hr'v; omega
      have hc'v' : c'.val = st.client_credits.val - 2 := by simp at hc'v; omega
      have hgt : p.remaining > 0#u32 := by scalar_tac
      refine ⟨r', c', ?_, hr'v', ?_⟩
      · unfold Dns.reduce_row
        have hne0 : p.remaining.val ≠ 0 := by omega
        simp [Array.index_mut_usize, index_ok _ _ hslotL, hpe, hgt, hr', hc', hne0]
      · simp only [R, reducedRow, DnsEngine.pendingCredits, hrem]
        omega
    · have hz : p.remaining.val = 0 := by omega
      have hng : ¬ p.remaining > 0#u32 := by scalar_tac
      refine ⟨p.remaining, st.client_credits, ?_, by omega, ?_⟩
      · unfold Dns.reduce_row
        simp [Array.index_mut_usize, index_ok _ _ hslotL, hpe, hng, hz]
      · simp only [R, reducedRow, DnsEngine.pendingCredits, hrem, hz]
  let p2 : Pending S A := { p with udp_size := size, remaining := r' }
  have hrow2 : RowOk cfg p2 := { hrow with work := by have := hrow.work; simp only [p2]; omega }
  have hview2 : pendView p2 = R := by
    simp only [p2, R, reducedRow, pendView, hr']
    rfl
  let st1 : Dns B L S A C Q P X :=
    { st with
      client_credits := c'
      lookups := { st.lookups with rows := st.lookups.rows.set slot p2 } }
  have hlive1 : live st1.lookups = (live st.lookups).set at'.val p2 :=
    live_set_at hlo at'.val hat slot hslot p2
  have hR : R.attempts = s.lookups[at'.val].attempts := by rw [hsp]; rfl
  refine ⟨st1, hrun, ?_⟩
  exact
    { agrees := h.agrees, capL := h.capL, capC := h.capC, capQ := h.capQ, capA := h.capA,
      capS := h.capS, ports := h.ports, clock := h.clock, tcpWait := h.tcpWait, replies := h.replies, now := h.now,
      zones := h.zones, asked := h.asked, nextHandle := h.nextHandle, rttsOk := h.rttsOk,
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
            rw [List.getElem_map, hsp]; rfl
          rw [hh, List.set_getElem_self]
        rw [this]; exact h.handles
      credits := by
        show c'.val = DnsEngine.clientCredits (s.lookups.set at'.val R)
        have hs := credits_set s.lookups at'.val hlen R
        rw [hsp] at hs
        rw [h.credits] at hc'
        omega
      connectionCount := h.connectionCount, connections := h.connections,
      openingCount := h.openingCount, opening := h.opening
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

/-- The live row with handle `handle`, when there is one: `find` gives its
position. -/
theorem find_handle_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (handle : U64) :
    ∃ r : Usize, slots.Slots.find (Pending.Insts.CoreMarkerCopy S A)
        (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) st.lookups handle = ok r ∧
      r.val = (live st.lookups).findIdx (fun row => decide (row.request.handle = handle)) :=
  find_spec (Pending.Insts.CoreMarkerCopy S A)
    (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) handle
    (fun row => decide (row.request.handle = handle)) (fun _ => rfl) st.lookups h.lookupsOk

/-- `Dns::reduce_udp` in both directions: where `ReduceAllowed` holds it is
the spec's `reduceUdp` transition, and where it fails nothing changes. -/
theorem reduce_udp_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (handle : U64) (size : U16) :
    (DnsEngine.Interface.ReduceAllowed cfg s handle.val (fin16 size) →
      ∃ st' s', Dns.reduce_udp st handle size = ok st' ∧
        DnsEngine.Transition cfg s (.reduceUdp handle.val (fin16 size)) none s' ∧ Rel cfg st' s') ∧
    (¬ DnsEngine.Interface.ReduceAllowed cfg s handle.val (fin16 size) →
      Dns.reduce_udp st handle size = ok st) := by
  have hlo := h.lookupsOk
  have hA : 0 < A.val := by have := h.capA; have := cfg.workPositive; omega
  obtain ⟨r, hfind, hr⟩ := find_handle_spec h handle
  have hlen := hlo.live_length
  -- The row with the handle, as the spec sees it.
  have hiff : ∀ q, q ∈ s.lookups ∧ q.request.handle = handle.val ↔
      ∃ p ∈ live st.lookups, p.request.handle = handle ∧ q = pendView p := by
    intro q
    rw [h.lookups]
    constructor
    · rintro ⟨hq, hh⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ⟨p, hp, UScalar.eq_of_val_eq (by simpa [pendView, lookupView] using hh), rfl⟩
    · rintro ⟨p, hp, hh, rfl⟩
      exact ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, by simp [pendView, lookupView, hh]⟩
  by_cases hfound : r.val < st.lookups.count.val
  · -- The handle is live, at position `r`.
    have hrl : r.val < (live st.lookups).length := by rw [hlen]; exact hfound
    have hfi : (live st.lookups).findIdx (fun row => decide (row.request.handle = handle)) <
        (live st.lookups).length := by rw [← hr]; exact hrl
    let p := (live st.lookups)[r.val]'hrl
    have hp : (live st.lookups)[r.val]? = some p := List.getElem?_eq_getElem hrl
    have hph : p.request.handle = handle := by
      have := List.findIdx_getElem (w := hfi)
      simp only [decide_eq_true_eq] at this
      simp only [p, hr]
      exact this
    obtain ⟨slot, hslotr, hslot⟩ := slot_spec (Pending.Insts.CoreMarkerCopy S A) st.lookups hlo r
      hfound
    obtain ⟨hslotL, hpe, hrowp, hlen', hsp⟩ := row_at h r hfound slot hslot hp
    have hlt : r < st.lookups.count := by scalar_tac
    have hsl : slot < L := by scalar_tac
    have hallowed := reduce_allowed_spec (cfg := cfg) p st.now size st.config.udp_receive hA
      h.agrees.udp
    have hnow : s.now = st.now.val := h.now
    -- `ReduceAllowed` is the row's test.
    have hred : DnsEngine.Interface.ReduceAllowed cfg s handle.val (fin16 size) ↔
        RowReducible cfg st.now.val (pendView p) (fin16 size) := by
      rw [reduceAllowed_iff, hnow]
      constructor
      · rintro ⟨q, hq, hqh, hrq⟩
        obtain ⟨p', hp', hp'h, rfl⟩ := (hiff q).mp ⟨hq, hqh⟩
        have hpp : pendView p' = pendView p := by
          have hn := h.handles
          rw [h.lookups, List.map_map] at hn
          have hp'm := hp'
          have hpm : p ∈ live st.lookups := List.getElem_mem hrl
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'm
          have hidx : i = r.val := by
            have := (List.Nodup.getElem_inj_iff hn (i := i) (j := r.val)
              (hi := by simpa using hi) (hj := by simpa using hrl)).mp (by
                simp [pendView, lookupView, hp'h, hph, p])
            exact this
          subst hidx
          rfl
        rw [← hpp]; exact hrq
      · intro hrq
        exact ⟨pendView p, by rw [h.lookups]; exact List.mem_map.mpr ⟨p, List.getElem_mem hrl, rfl⟩,
          by simp [pendView, lookupView, hph], hrq⟩
    constructor
    · intro hb
      have hdec : decide (RowReducible cfg st.now.val (pendView p) (fin16 size)) = true :=
        decide_eq_true (hred.mp hb)
      obtain ⟨st', hrun, hrel⟩ := reduce_row_spec h r hfound slot hslot hp size
      refine ⟨st', _, ?_, ?_, hrel⟩
      · simp [Dns.reduce_udp, hfind, hlt, hfound, hslotr, hsl, hslotL, index_ok _ _ hslotL, hpe,
          hallowed, hdec,
          hrun]
      · have hrr := hred.mp hb
        obtain ⟨he, hat', hn, h1, h2, h3⟩ := hrr
        have ht := DnsEngine.Transition.reduceUdp (cfg := cfg) s (pendView p) (fin16 size)
          (by rw [h.lookups]; exact List.mem_map.mpr ⟨p, List.getElem_mem hrl, rfl⟩) he hat'
          (by rw [hnow]; exact hn) h1 h2 h3
        have hhv : (pendView p).request.handle = handle.val := by
          simp [pendView, lookupView, hph]
        rw [hhv] at ht
        convert ht using 2
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp only [List.getElem_set, List.getElem_map]
        by_cases hi : r.val = i
        · subst hi
          simp only [↓reduceIte, hsp, hhv, reducedRow]
        · have hi' : i < s.lookups.length := by simpa using h1
          have hne : (s.lookups[i]'hi').request.handle ≠ handle.val := by
            intro he
            have hn := h.handles
            have := (List.Nodup.getElem_inj_iff hn (i := i) (j := r.val)
              (hi := by simpa using hi') (hj := by simpa using hlen')).mp (by
                simp only [List.getElem_map, he, hsp, hhv])
            exact hi this.symm
          simp only [hi, ↓reduceIte, hne]
    · intro hb
      have hdec : decide (RowReducible cfg st.now.val (pendView p) (fin16 size)) = false :=
        decide_eq_false (fun hrr => hb (hred.mpr hrr))
      simp [Dns.reduce_udp, hfind, hlt, hfound, hslotr, hsl, hslotL, index_ok _ _ hslotL, hpe,
        hallowed, hdec]
  · -- No live row has the handle.
    have hnone : ¬ DnsEngine.Interface.ReduceAllowed cfg s handle.val (fin16 size) := by
      rw [reduceAllowed_iff]
      rintro ⟨q, hq, hqh, -⟩
      obtain ⟨p, hp, hph, -⟩ := (hiff q).mp ⟨hq, hqh⟩
      have hlt : (live st.lookups).findIdx (fun row => decide (row.request.handle = handle)) <
          (live st.lookups).length :=
        List.findIdx_lt_length.mpr ⟨p, hp, by simp [hph]⟩
      rw [← hr, hlen] at hlt
      exact hfound hlt
    have hnlt : ¬ r < st.lookups.count := by scalar_tac
    exact ⟨fun hb => absurd hb hnone, fun _ => by simp [Dns.reduce_udp, hfind, hnlt, hfound]⟩

/-- The spec's only transition on a size fallback rewrites the row with
the handle. -/
theorem reduceUdp_inv {s : DnsEngine.State} {handle : Nat} {size : Fin (2^16)} :
    ∀ {i o t}, DnsEngine.Transition cfg s i o t → i = .reduceUdp handle size →
      o = none ∧ ∃ p ∈ s.lookups, p.request.handle = handle ∧
        t = { s with lookups := s.lookups.map fun x =>
          if x.request.handle = p.request.handle then
            { p with udpSize := size, remaining := p.remaining - 1 }
          else x } := by
  intro i o t ht hi
  cases ht <;> simp only [DnsEngine.Input.reduceUdp.injEq, reduceCtorEq] at hi
  rename_i p size' hp _ _ _ _ _ _
  obtain ⟨rfl, rfl⟩ := hi
  exact ⟨rfl, p, hp, rfl, rfl⟩

/-- `Input::ReduceUdp` under `ReduceAllowed` (what the layers below supply)
is the spec's `reduceUdp`. -/
theorem reduceUdp_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (handle : U64) (size : U16) (hb : DnsEngine.Interface.ReduceAllowed cfg s handle.val (fin16 size)) :
    ∃ st' s', Dns.step ob st (.ReduceUdp handle size) = ok (none, st') ∧
      DnsEngine.Transition cfg s (.reduceUdp handle.val (fin16 size)) none s' ∧ Rel cfg st' s' := by
  obtain ⟨st', s', hrun, ht, hrel⟩ := (reduce_udp_spec h handle size).1 hb
  exact ⟨st', s', by simp [Dns.step, hrun], ht, hrel⟩

/-- The spec has a size-fallback transition exactly where `ReduceAllowed`
holds: the premises of `Transition.reduceUdp` are its conjuncts, and no
other constructor takes a `.reduceUdp` input. -/
theorem reduceUdp_enabled_iff {s : DnsEngine.State} {handle : Nat} {size : Fin (2^16)} :
    (∃ o t, DnsEngine.Transition cfg s (.reduceUdp handle size) o t) ↔
      DnsEngine.Interface.ReduceAllowed cfg s handle size := by
  constructor
  · rintro ⟨o, t, ht⟩
    have key : ∀ {i o t}, DnsEngine.Transition cfg s i o t → i = .reduceUdp handle size →
        DnsEngine.Interface.ReduceAllowed cfg s handle size := by
      intro i o t ht hi
      cases ht <;> simp only [DnsEngine.Input.reduceUdp.injEq, reduceCtorEq] at hi
      rename_i p size' hp he ha hn h1 h2 h3
      obtain ⟨rfl, rfl⟩ := hi
      exact ⟨p, hp, rfl, he, ha, hn, h1, h2, h3⟩
    exact key ht rfl
  · rintro ⟨p, hp, rfl, he, ha, hn, h1, h2, h3⟩
    exact ⟨_, _, .reduceUdp s p size hp he ha hn h1 h2 h3⟩

/-- Where `ReduceAllowed` fails the engine refuses the fallback (no output,
no change), and the spec has no transition on that input. -/
theorem reduceUdp_refused {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (handle : U64) (size : U16) (hb : ¬ DnsEngine.Interface.ReduceAllowed cfg s handle.val (fin16 size)) :
    Dns.step ob st (.ReduceUdp handle size) = ok (none, st) ∧
      ¬ ∃ o t, DnsEngine.Transition cfg s (.reduceUdp handle.val (fin16 size)) o t := by
  have hrun := (reduce_udp_spec h handle size).2 hb
  exact ⟨by simp [Dns.step, hrun], fun he => hb (reduceUdp_enabled_iff.mp he)⟩

end DnsEngineRust

#print axioms DnsEngineRust.reduce_allowed_spec
#print axioms DnsEngineRust.reduce_row_spec
#print axioms DnsEngineRust.reduce_udp_spec
#print axioms DnsEngineRust.reduceUdp_step
#print axioms DnsEngineRust.reduceUdp_enabled_iff
#print axioms DnsEngineRust.reduceUdp_refused
#print axioms DnsEngineRust.reduceUdp_inv
