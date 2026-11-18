import DhcpClientGiveUp
import DhcpClientStartTimer
import DhcpClientRetry
import DhcpClientTimers
import DhcpClientInv

/-! # The timers that wait for room

`fire_ordinary_spec`: for a due choice, start, retransmission or give-up
timer, the translated `fire_ordinary` either takes the `ClientTimer` step
of that kind to a related state, or, when the queue lacks the room
`ClientOutputRoom` asks for, refuses with the state unchanged (the
`ClientPump.full` side). A due choice with an acceptable collected offer
is `ClientTimer.choose` of the first such offer; with none it is
`ClientTimer.rejectOffers` (RFC 2131 sections 4.4.1 and 4.4.4).

The facts about collected offers (`OfferFacts`, and `OfferFact` of the
chosen one) and the counter bounds are hypotheses here; they belong to
the client invariant. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- A collected row's offer is among the collected offers. -/
theorem mem_offers {s : Client B OFFERS OUT} {i : Nat}
    (hi : i < s.offer_count.val) (hO : i < OFFERS.val) {o : Offer B}
    (ho : s.offers.val[i]'(by simp [s.offers.property, hO]) = some o) : o ∈ offers s := by
  unfold offers
  rw [List.mem_filterMap]
  refine ⟨some o, ?_, rfl⟩
  have hlen : i < (s.offers.val.take s.offer_count.val).length := by
    simp [s.offers.property]; omega
  have := List.getElem_mem hlen
  rw [List.getElem_take] at this
  rwa [ho] at this

/-- Every collected offer is in a collected row. -/
theorem offers_mem {s : Client B OFFERS OUT} {o : Offer B} (ho : o ∈ offers s) :
    ∃ i, ∃ (hO : i < OFFERS.val), i < s.offer_count.val ∧
      s.offers.val[i]'(by simp [s.offers.property, hO]) = some o := by
  unfold offers at ho
  rw [List.mem_filterMap] at ho
  obtain ⟨x, hx, hxo⟩ := ho
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_take, s.offers.property] at hj
  refine ⟨j, by omega, by omega, ?_⟩
  rw [List.getElem_take] at hxo
  simpa using hxo

/-- The ordinary timers: a `ClientTimer` step keeping the Rust's own
bookkeeping (`Frame`), or a refusal for room. -/
theorem fire_ordinary_frame (he : EntropyRel einst e r) (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState} (h : Related msg c s a)
    (hw : Within a) (hidx : a.entropyIndex + 2 ≤ 2 * limit)
    (htries : a.tries + 1 ≤ 2 * limit) (hOUT : OUT.val + 6 ≤ Usize.max)
    (hfacts : OfferFacts msg c s) (hch : ∀ o, s.chosen = some o → OfferFact msg c o)
    (t : Timer) (ht : t = .Choose ∨ t = .Start ∨ t = .Retry ∨ t = .GiveUp)
    (hk : DhcpEngineSpec.timerKind c a = some (timerKind t)) :
    ∃ b s', Client.fire_ordinary inst cl einst s e t = ok (b, s') ∧
      ((b = false ∧ s' = s ∧ ¬ DhcpEngineSpec.ClientOutputRoom c a) ∨
        (b = true ∧ Frame msg c s s' ∧
          ∃ a', DhcpEngineSpec.ClientTimer c r a a' ∧ Related msg c s' a')) := by
  unfold Client.fire_ordinary
  rw [output_room_spec h hOUT]
  simp only [bind_ok]
  by_cases hroom : DhcpEngineSpec.ClientOutputRoom c a
  swap
  · simp only [hroom, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨false, s, rfl, Or.inl ⟨rfl, rfl, not_false⟩⟩
  simp only [hroom, decide_true, ↓reduceIte]
  have hlt : a.outputs.length < c.outputCapacity := by
    unfold DhcpEngineSpec.ClientOutputRoom at hroom; omega
  have hidx1 : a.entropyIndex + 1 ≤ 2 * limit := by omega
  rcases ht with rfl | rfl | rfl | rfl
  · -- the choice
    have hk' : DhcpEngineSpec.timerKind c a = some .choose := hk
    obtain ⟨f, hf1, hfv⟩ := first_acceptable_spec (inst := inst) (cl := cl) s h.rows
    simp only [hf1, bind_ok]
    rcases hfv with ⟨hlt1, hacc⟩ | ⟨hfeq, hnone⟩
    · have hO : f.val < OFFERS.val := by have := h.rows.1; omega
      have hfo : f < OFFERS := (UScalar.lt_equiv _ _).mpr hO
      obtain ⟨o, ho⟩ : ∃ o, s.offers.val[f.val]'(by simp [s.offers.property, hO]) = some o := by
        have := (h.rows.2 f.val hO).1 hlt1
        exact Option.isSome_iff_exists.mp this
      have hfact := hfacts f.val hO o ho
      have hoacc : o.acceptable = true := by
        unfold acceptableRow at hacc
        rw [List.getElem?_eq_getElem (by simp [s.offers.property, hO]), ho] at hacc
        exact hacc
      obtain ⟨s', hs', hr', hch', hoff, -, hah⟩ :=
        choose_spec (inst := inst) (cl := cl) he hf h hw hlt f hO ho hfact
      refine ⟨true, s', by simp [hfo, hs'], Or.inr ⟨rfl, Frame.of_offers hah hoff hch', _, ?_, hr'⟩⟩
      obtain ⟨xs, -, rfl⟩ := h.queue
      refine DhcpEngineSpec.ClientTimer.choose _ _ hk' ?_ ?_ ?_ hroom
      · exact List.mem_map.mpr ⟨o, mem_offers hlt1 hO ho, rfl⟩
      · rw [hfact.server]; rfl
      · rw [← hfact.acceptable]; exact hoacc
    · have hfo : ¬ f < OFFERS := fun hh => by rw [hfeq] at hh; have := (UScalar.lt_equiv _ _).mp hh; omega
      obtain ⟨ar, hclear, hnil⟩ := clear_offers_spec (inst := inst) (cl := cl) s
      have hrej : ∀ o ∈ a.offers, DhcpEngineSpec.acceptableOffer c o = false := by
        obtain ⟨xs, -, rfl⟩ := h.queue
        intro m hm
        obtain ⟨o, hmo, rfl⟩ := List.mem_map.mp hm
        obtain ⟨i, hO, hi, hio⟩ := offers_mem hmo
        have hfact := hfacts i hO o hio
        rw [← hfact.acceptable]
        have := hnone i hi
        unfold acceptableRow at this
        rw [List.getElem?_eq_getElem (by simp [s.offers.property, hO]), hio] at this
        exact this
      obtain ⟨xs, hq, rfl⟩ := h.queue
      let s1 : Client B OFFERS OUT :=
        { s with offers := ar, offer_count := 0#usize, choose_at := none }
      have h1 : Related msg c s1 { view msg s xs with offers := [], chooseAt := none } := by
        refine ⟨h.fixed, ?_, xs, hq, ?_⟩
        · exact empty_rows { s with choose_at := none } ar hnil
        · simp [s1, view, offers]
      obtain ⟨s', hs', hr', hk1⟩ := retry_spec (inst := inst) (cl := cl) he h1 hw hidx htries
        hlt (by simpa [s1] using hch)
      have hf1 : Frame msg c s s1 := Frame.of_empty rfl hnil (Or.inl rfl)
      refine ⟨true, s', ?_, Or.inr ⟨rfl, hf1.trans hk1.frame, _,
        DhcpEngineSpec.ClientTimer.rejectOffers _ hk' hrej hroom, hr'⟩⟩
      simp only [hfo, ↓reduceIte, hclear, bind_ok]
      simp only [s1] at hs'
      simp [hs']
  · -- the start
    have hk' : DhcpEngineSpec.timerKind c a = some .start := hk
    obtain ⟨s', hs', hr', -, hfr⟩ := start_spec (inst := inst) (cl := cl) he h hw hidx hlt
    exact ⟨true, s', by simp [hs'], Or.inr ⟨rfl, hfr, _,
      DhcpEngineSpec.ClientTimer.start _ hk' hroom, hr'⟩⟩
  · -- a retransmission
    have hk' : DhcpEngineSpec.timerKind c a = some .retry := hk
    obtain ⟨s', hs', hr', hk1⟩ := retry_spec (inst := inst) (cl := cl) he h hw hidx htries hlt hch
    exact ⟨true, s', by simp [hs'], Or.inr ⟨rfl, hk1.frame, _,
      DhcpEngineSpec.ClientTimer.retry _ hk' hroom, hr'⟩⟩
  · -- giving up
    have hk' : DhcpEngineSpec.timerKind c a = some .giveUp := hk
    obtain ⟨s', hs', hr', hfr⟩ := give_up_spec (inst := inst) (cl := cl) he hf h hw hlt
    exact ⟨true, s', by simp [hs'], Or.inr ⟨rfl, hfr, _,
      DhcpEngineSpec.ClientTimer.giveUp _ hk' hroom, hr'⟩⟩

/-- The lease a due T1 or T2 timer acts on. -/
theorem lease_of_kind {a : DhcpEngineSpec.ClientState} {k : DhcpEngineSpec.TimerKind}
    (hk : DhcpEngineSpec.timerKind c a = some k) (hkk : k = .renew ∨ k = .rebind) :
    ∃ l, a.lease = some l := by
  cases hal : a.lease with
  | some l => exact ⟨l, rfl⟩
  | none =>
    exfalso
    unfold DhcpEngineSpec.timerKind at hk
    simp only [hal, Option.any_none, Bool.false_eq_true, ↓reduceIte, Bool.and_false] at hk
    rcases hkk with rfl | rfl <;> split_ifs at hk <;> simp_all

/-- `fire`: one `ClientTimer` step to a related state, or no step with the
state unchanged and `ClientPump` ending there (`done` with no timer due,
`full` when the due timer waits for room). -/
theorem fire_frame (he : EntropyRel einst e r) (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState} (h : Related msg c s a)
    (hw : Within a) (hstart : s.started_at.val ≤ limit)
    (hidx : a.entropyIndex + 2 ≤ 2 * limit) (htries : a.tries + 1 ≤ 2 * limit)
    (hOUT : OUT.val + 6 ≤ Usize.max)
    (hcharge : DhcpEngineSpec.ClientOutputBound.charge a ≤ c.outputCapacity)
    (hfacts : OfferFacts msg c s) (hch : ∀ o, s.chosen = some o → OfferFact msg c o) :
    ∃ b s', Client.fire inst cl einst s e = ok (b, s') ∧
      ((b = false ∧ s' = s ∧ DhcpEngineSpec.ClientPump c r a a) ∨
        (b = true ∧ Frame msg c s s' ∧
            ∃ a', DhcpEngineSpec.ClientTimer c r a a' ∧ Related msg c s' a')) := by
  obtain ⟨t, ht, htk⟩ := timer_spec (inst := inst) (cl := cl) h hstart
  have hs_lease : ∀ x, s.lease = x → ({ s with lease := x } : Client B OFFERS OUT) = s := by
    intro x hx; rw [← hx]
  -- No timer, expiry and candidate expiry: `fire_expiry`.
  have hexp : DhcpEngineSpec.timerKind c a = none ∨
      DhcpEngineSpec.timerKind c a = some .expire ∨
      DhcpEngineSpec.timerKind c a = some .candidateExpire →
      ∃ b s', Client.fire inst cl einst s e = ok (b, s') ∧
        ((b = false ∧ s' = s ∧ DhcpEngineSpec.ClientPump c r a a) ∨
          (b = true ∧ Frame msg c s s' ∧
            ∃ a', DhcpEngineSpec.ClientTimer c r a a' ∧ Related msg c s' a')) := by
    intro hk
    obtain ⟨b, s', hs', hr⟩ := fire_expiry (inst := inst) (cl := cl) he h hw hstart hcharge hk
    refine ⟨b, s', hs', ?_⟩
    rcases hr with ⟨hb, hs, hnone⟩ | hstep
    · exact Or.inl ⟨hb, hs, DhcpEngineSpec.ClientPump.done _ hnone⟩
    · exact Or.inr hstep
  cases t with
  | none => exact hexp (Or.inl (by simpa using htk.symm))
  | some k =>
    have hk : DhcpEngineSpec.timerKind c a = some (timerKind k) := by simpa using htk.symm
    -- The ordinary timers.
    have hord : ∀ k', (k' = .Choose ∨ k' = .Start ∨ k' = .Retry ∨ k' = .GiveUp) →
        DhcpEngineSpec.timerKind c a = some (timerKind k') →
        ∃ b s', Client.fire_ordinary inst cl einst s e k' = ok (b, s') ∧
          ((b = false ∧ s' = s ∧ DhcpEngineSpec.ClientPump c r a a) ∨
            (b = true ∧ Frame msg c s s' ∧
            ∃ a', DhcpEngineSpec.ClientTimer c r a a' ∧ Related msg c s' a')) := by
      intro k' hk' hkk
      obtain ⟨b, s', hs', hr⟩ := fire_ordinary_frame (inst := inst) (cl := cl) he hf h hw hidx
        htries hOUT hfacts hch k' hk' hkk
      refine ⟨b, s', hs', ?_⟩
      rcases hr with ⟨hb, hs, hnr⟩ | hstep
      · refine Or.inl ⟨hb, hs, DhcpEngineSpec.ClientPump.full _ hnr ?_ ?_ ?_ ?_⟩ <;>
          rw [hkk] <;> rcases hk' with rfl | rfl | rfl | rfl <;> simp [timerKind]
      · exact Or.inr hstep
    -- T1 and T2.
    have hren : ∀ (rebinding : Bool) (L : Lease B), s.lease = some L →
        DhcpEngineSpec.timerKind c a =
          some (if rebinding then .rebind else .renew) →
        ∃ s', Client.begin_renewal inst cl einst s e rebinding = ok s' ∧ Frame msg c s s' ∧
          ∃ a', DhcpEngineSpec.ClientTimer c r a a' ∧ Related msg c s' a' := by
      intro rebinding L hL hkr
      obtain ⟨xs, hq, rfl⟩ := h.queue
      have hl : (view msg s xs).lease = some (lease msg (s.config.fallback.val.map parameter) L) := by
        simp [view, hL]
      obtain ⟨s', hs', hr', hk1⟩ := begin_renewal_spec (inst := inst) (cl := cl) he h hw
        (by omega) (room_of_charge hl hcharge) hL rebinding
      refine ⟨s', hs', hk1.frame, _, ?_, hr'⟩
      cases rebinding
      · exact DhcpEngineSpec.ClientTimer.renew _ _ (by simpa using hkr) hl
      · exact DhcpEngineSpec.ClientTimer.rebind _ _ (by simpa using hkr) hl
    unfold Client.fire
    rw [ht]
    simp only [bind_ok]
    cases k with
    | Expire =>
      obtain ⟨b, s', hs', hr⟩ := hexp (Or.inr (Or.inl (by simpa [timerKind] using hk)))
      refine ⟨b, s', ?_, hr⟩
      unfold Client.fire at hs'
      rw [ht] at hs'
      simpa only [bind_ok] using hs'
    | CandidateExpire =>
      obtain ⟨b, s', hs', hr⟩ := hexp (Or.inr (Or.inr (by simpa [timerKind] using hk)))
      refine ⟨b, s', ?_, hr⟩
      unfold Client.fire at hs'
      rw [ht] at hs'
      simpa only [bind_ok] using hs'
    | Rebind =>
      obtain ⟨l, hl⟩ := lease_of_kind hk (Or.inr rfl)
      obtain ⟨L, hL⟩ : ∃ L, s.lease = some L := by
        obtain ⟨xs, -, rfl⟩ := h.queue
        cases hsl : s.lease with
        | none => simp [view, hsl] at hl
        | some L => exact ⟨L, rfl⟩
      obtain ⟨s', hs', hstep⟩ := hren true L hL (by simpa [timerKind] using hk)
      refine ⟨true, s', ?_, Or.inr ⟨rfl, hstep⟩⟩
      simp only [hL, bind_ok, uncurry_apply_pair]
      rw [hs_lease _ hL]
      simp only [hs', bind_ok]
    | Renew =>
      obtain ⟨l, hl⟩ := lease_of_kind hk (Or.inl rfl)
      obtain ⟨L, hL⟩ : ∃ L, s.lease = some L := by
        obtain ⟨xs, -, rfl⟩ := h.queue
        cases hsl : s.lease with
        | none => simp [view, hsl] at hl
        | some L => exact ⟨L, rfl⟩
      obtain ⟨s', hs', hstep⟩ := hren false L hL (by simpa [timerKind] using hk)
      refine ⟨true, s', ?_, Or.inr ⟨rfl, hstep⟩⟩
      simp only [hL, bind_ok, uncurry_apply_pair]
      rw [hs_lease _ hL]
      simp only [hs', bind_ok]
    | Choose | Start | Retry | GiveUp =>
      obtain ⟨b, s', hs', hr⟩ := hord _ (by simp) hk
      refine ⟨b, s', ?_, hr⟩
      cases hsl : s.lease with
      | none =>
        simp only [bind_ok, uncurry_apply_pair]
        rw [hs_lease _ hsl]
        exact hs'
      | some L =>
        simp only [bind_ok, uncurry_apply_pair]
        rw [hs_lease _ hsl]
        exact hs'


/-- The ordinary timers under the client invariant: a `ClientTimer` step
to a related state that again has `Inv`, with one step of the budget
used, or a refusal for room with the state unchanged. -/
theorem fire_ordinary_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState} (h : Related msg c s a)
    (hi : Inv msg c s a) {n : Nat} (hb : Budget (n + 1) a) (hOUT : OUT.val + 6 ≤ Usize.max)
    (t : Timer) (ht : t = .Choose ∨ t = .Start ∨ t = .Retry ∨ t = .GiveUp)
    (hk : DhcpEngineSpec.timerKind c a = some (timerKind t)) :
    ∃ b s', Client.fire_ordinary inst cl einst s e t = ok (b, s') ∧
      ((b = false ∧ s' = s ∧ ¬ DhcpEngineSpec.ClientOutputRoom c a) ∨
        (b = true ∧ ∃ a', DhcpEngineSpec.ClientTimer c r a a' ∧ Related msg c s' a' ∧
          Inv msg c s' a' ∧ Budget n a')) := by
  obtain ⟨b, s', hs', hr⟩ := fire_ordinary_frame (inst := inst) (cl := cl) he hf h hb.within
    (by have := hb.2.1; omega) (by have := hb.2.2; omega) hOUT hi.facts hi.chosen t ht hk
  refine ⟨b, s', hs', ?_⟩
  rcases hr with hno | ⟨hb', hfr, a', hstep, hr'⟩
  · exact Or.inl hno
  · exact Or.inr ⟨hb', a', hstep, hr', Inv.timer hi hb hstep hfr⟩

/-- `fire` under the client invariant: one `ClientTimer` step to a
related state that again has `Inv`, with one step of the budget used; or
no step, with the state unchanged and `ClientPump` ending there (`done`
with no timer due, `full` when the due timer waits for room). So `fire`
applies again to its own output while the budget lasts. -/
theorem fire_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState} (h : Related msg c s a)
    (hi : Inv msg c s a) {n : Nat} (hb : Budget (n + 1) a) (hOUT : OUT.val + 6 ≤ Usize.max) :
    ∃ b s', Client.fire inst cl einst s e = ok (b, s') ∧
      ((b = false ∧ s' = s ∧ DhcpEngineSpec.ClientPump c r a a) ∨
        (b = true ∧ ∃ a', DhcpEngineSpec.ClientTimer c r a a' ∧ Related msg c s' a' ∧
          Inv msg c s' a' ∧ Budget n a')) := by
  obtain ⟨b, s', hs', hr⟩ := fire_frame (inst := inst) (cl := cl) he hf h hb.within
    (hi.started_at h) (by have := hb.2.1; omega) (by have := hb.2.2; omega) hOUT hi.charge
    hi.facts hi.chosen
  refine ⟨b, s', hs', ?_⟩
  rcases hr with hno | ⟨hb', hfr, a', hstep, hr'⟩
  · exact Or.inl hno
  · exact Or.inr ⟨hb', a', hstep, hr', Inv.timer hi hb hstep hfr⟩

end Client

end DhcpClient

#print axioms DhcpClient.fire_ordinary_spec
#print axioms DhcpClient.fire_spec
#print axioms DhcpClient.fire_ordinary_frame
#print axioms DhcpClient.fire_frame
