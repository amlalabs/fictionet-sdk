import IpAnsweredHoles

/-!
# The neighbors' work settles a calm engine

Spec-only. From a state with no ICMP work and no reassembly (`Calm`), the
neighbors' own work reaches a state that holds nothing but the three caches
(`served_settled`): the transport releases every delivery, one tick to a late
enough time lets every remembered Identification and every sent packet
expire, and both neighbors pull their queues empty. Its storage is exactly
the caches' (`settled_storage`).

So from a calm state whose caches leave seventeen octets of the budget, the
settings and the size and source queries are answered (`answered_calm`): the
part of `Answered` that holds on the spec as it is. The premise on the
caches is the room `Config.Valid` does not yet guarantee (I16 hole 6).
-/

namespace IpSpec

/-- The transport can release every delivery it holds. -/
theorem served_released (cfg : Config) :
    ∀ (q : List Delivery) (s : Machine), s.delivered = q → s.Fits cfg →
      Served cfg s { s with delivered := [] }
  | [], s, h, _ => by
    have e : ({ s with delivered := [] } : Machine) = s := by rw [← h]
    rw [e]
    exact .refl
  | d :: rest, s, h, fits => by
    have next : s.forgetDelivery 0 = { s with delivered := rest } := by
      simp only [Machine.forgetDelivery, h, List.eraseIdx_cons_zero]
    have step : Admitted cfg s (.releaseDelivery d) (s.forgetDelivery 0) :=
      .accept (.releaseDelivery s d 0 (by simp [h])) (forget_fits fits 0)
    have fits' := step.fits fits
    rw [next] at step fits'
    exact steps_head (.releaseDelivery d) (.mk trivial step)
      (served_released cfg rest { s with delivered := rest } rfl fits')

theorem le_sum_map {α : Type} (f : α → Nat) : ∀ (xs : List α) (x : α), x ∈ xs → f x ≤ (xs.map f).sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := le_sum_map f ys x h
      simp only [List.map_cons, List.sum_cons]
      omega

/-- A tick to a time at which every remembered Identification and every sent
packet has expired leaves neither, from a calm state. -/
theorem tick_settles {cfg : Config} {s after : Machine} {T : Nat} (calm : Calm s)
    (dueR : ∀ e ∈ s.recent, e.2 ≤ T) (dueS : ∀ p ∈ s.sent, p.expires ≤ T)
    (h : Admitted cfg s (.tick T) after) :
    after.recent = [] ∧ after.sent = [] ∧ after.delivered = s.delivered := by
  have r0 : s.recent.filter (fun e => decide (T < e.2)) = [] :=
    List.filter_eq_nil_iff.mpr (fun e m => by simpa using dueR e m)
  have s0 : s.sent.filter (fun p => decide (T < p.expires)) = [] :=
    List.filter_eq_nil_iff.mpr (fun p m => by simpa using dueS p m)
  cases h with
  | congested lower _ _ => exact False.elim lower
  | accept tr _ =>
    cases tr with
    | tick _ _ _ handled =>
      have errors : (s.tick cfg T).errors = [] := by
        show s.errors ++ (s.slots.filter (due cfg T)).filterMap expiryReport = []
        rw [calm.errors, calm.slots]
        rfl
      have same := icmpDrain_calm handled calm.controls errors
      subst same
      exact ⟨r0, s0, rfl⟩
    | tickFull _ _ _ => exact ⟨r0, s0, rfl⟩

/-- From a calm state the neighbors' work reaches a calm state that holds no
output, no frame, no delivery, no remembered Identification and no sent
packet, with the three caches as they were. -/
theorem served_settled {cfg : Config} {s : Machine} (fits : s.Fits cfg) (calm : Calm s) :
    ∃ s', Served cfg s s' ∧ Calm s' ∧ s'.received = [] ∧ s'.transmitted = [] ∧
      s'.delivered = [] ∧ s'.recent = [] ∧ s'.sent = [] ∧ s'.routes = s.routes ∧
      s'.failed = s.failed ∧ s'.pathMtu = s.pathMtu := by
  have r1 := served_released cfg s.delivered s rfl fits
  have f1 := r1.fits fits
  have c1 : Calm ({ s with delivered := [] } : Machine) :=
    ⟨calm.icmp, calm.slots, calm.controls, calm.errors⟩
  have late : ∃ T, s.now ≤ T ∧ (∀ e ∈ s.recent, e.2 ≤ T) ∧ ∀ p ∈ s.sent, p.expires ≤ T :=
    ⟨s.now + (s.recent.map Prod.snd).sum + (s.sent.map SentPacket.expires).sum, by omega,
      fun e m => by have := le_sum_map Prod.snd s.recent e m; omega,
      fun p m => by have := le_sum_map SentPacket.expires s.sent p m; omega⟩
  obtain ⟨T, later, dueR, dueS⟩ := late
  obtain ⟨s2, t2⟩ := tick_admitted cfg { s with delivered := [] } T later f1
  obtain ⟨q1, q2, q3⟩ := tick_settles c1 dueR dueS t2
  have step2 : ServedStep cfg { s with delivered := [] } (.tick T) s2 := .mk trivial t2
  obtain ⟨c2, k1, k2, k3⟩ := servedStep_calm step2 c1
  have r3 := served_pulled cfg s2 (t2.fits f1)
  exact ⟨{ s2 with received := [], transmitted := [] },
    Admission.Steps.trans (Admission.Steps.trans r1 (steps_head (.tick T) step2 .refl)) r3,
    ⟨c2.icmp, c2.slots, c2.controls, c2.errors⟩, rfl, rfl, q3, q1, q2, k1, k2, k3⟩

/-- A settled state holds exactly its caches. -/
theorem settled_storage {s : Machine} (calm : Calm s) (received : s.received = [])
    (transmitted : s.transmitted = []) (delivered : s.delivered = []) (recent : s.recent = [])
    (sent : s.sent = []) : s.storage = s.cached := by
  unfold Machine.storage Machine.cached
  rw [calm.icmp, calm.slots, calm.controls, calm.errors, received, transmitted, delivered,
    recent, sent]
  simp only [storageList_nil]
  omega

/-- The part of `Answered` that holds today: from a calm state whose caches
leave seventeen octets of the budget, a TTL or Hop Limit setting, a
GET_MAXSIZES and a GET_SRCADDR are answered once the neighbors have done
their work. -/
theorem answered_calm {cfg : Config} (valid : cfg.Valid) {s : Machine} (fits : s.Fits cfg)
    (calm : Calm s) (room : s.cached + 17 ≤ cfg.stateBudget) (msg : Message)
    (simple : match msg with
      | .setTtl _ | .setHopLimit _ | .maxSizes _ _ _ _ | .sourceFor _ _ _ => True
      | _ => False) :
    ∃ s' after, Served cfg s s' ∧ Admitted cfg s' msg after := by
  obtain ⟨s', run, c', e1, e2, e3, e4, e5, k1, k2, k3⟩ := served_settled fits calm
  have fits' := run.fits fits
  have st : s'.storage = s.cached := by
    rw [settled_storage c' e1 e2 e3 e4 e5]
    unfold Machine.cached
    rw [k1, k2, k3]
  have row : s'.received.length < cfg.receivedRows := by
    rw [e1]
    exact valid.rows.1
  cases msg with
  | setTtl v =>
    obtain ⟨after, h⟩ := setTtl_answered fits' v (by omega) row
    exact ⟨s', after, run, h⟩
  | setHopLimit v =>
    obtain ⟨after, h⟩ := setHopLimit_answered fits' v (by omega) row
    exact ⟨s', after, run, h⟩
  | maxSizes l r t v =>
    obtain ⟨after, h⟩ := maxSizes_answered fits' l r t v (by omega) row
    exact ⟨s', after, run, h⟩
  | sourceFor r t v =>
    obtain ⟨after, h⟩ := sourceFor_answered fits' r t v (by omega) row
    exact ⟨s', after, run, h⟩
  | _ => exact False.elim simple

end IpSpec

#print axioms IpSpec.served_settled
#print axioms IpSpec.answered_calm
