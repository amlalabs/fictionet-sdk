import DhcpClientTimer
import DhcpEngineSpec.ClientOutputBound

/-! # Expiry: restart and the expiry timers

`restart_spec`: the translated `restart` is `restartClient` (RFC 2131
sections 3.1, 3.2 and 4.4.5: stop using the lease and start again after a
random delay). `expire_spec`: the translated `expire` is `expireClient`
(the stop notice, then the restart). With `timer_spec`, these are the
whole `ClientTimer.expire` and `ClientTimer.candidateExpire` steps
(`expire_timer`, `candidate_expire_timer`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

theorem within_view {s : Client B OFFERS OUT} {xs : List (Output B)}
    (hw : Within (view msg s xs)) :
    s.now.val ≤ limit ∧ s.entropy_index.val ≤ 2 * limit ∧ s.tries.val ≤ 2 * limit := by
  simpa [Within, view] using hw

/-- `restartClient`. -/
theorem restart_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a) (d : U64)
    (hd : d.val ≤ 10000) :
    ∃ s', Client.restart inst cl einst s e d = ok s' ∧
      Related msg c s' (DhcpEngineSpec.restartClient r a d.val) ∧ s'.outputs = s.outputs ∧
      Frame msg c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨hnow, hidx, -⟩ := within_view hw
  obtain ⟨j, hj, hjv⟩ := draw_spec he s.entropy_index 9000#u64
  have hjle : j.val ≤ 9000 := by
    have := (r.bounded s.entropy_index.val (9000#u64).val).isLt
    simp at this
    omega
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.now) (y := d)
    (by unfold limit at hnow; scalar_tac))
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.add_spec (x := i) (y := 1000#u64)
    (by unfold limit at hnow; scalar_tac))
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.add_spec (x := i1) (y := j)
    (by unfold limit at hnow; scalar_tac))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.add_spec (x := s.entropy_index) (y := 1#u64)
    (by unfold limit at hidx; scalar_tac))
  obtain ⟨a', hclear, hnone⟩ := clear_offers_spec (inst := inst) (cl := cl)
    { s with next_at := some i2, phase := Phase.Init, entropy_index := i3, lease := none,
             candidate := none, chosen := none, remembered := none }
  refine ⟨{ s with
      next_at := some i2, phase := Phase.Init, entropy_index := i3, lease := none,
      candidate := none, chosen := none, remembered := none, offers := a',
      offer_count := 0#usize, choose_at := none, tries := 0#u64, started_at := s.now,
      known_tried := false, inform_address := none }, ?_, ?_, rfl,
    Frame.of_empty rfl hnone (Or.inr rfl)⟩
  · unfold Client.restart
    simp only [hj, hi, hi1, hi2, hi3, bind_ok, hclear]
  · refine ⟨h.fixed, ⟨by simp, fun k hk => ⟨fun h => by simp at h,
      fun _ => hnone k hk⟩⟩, xs, hq, ?_⟩
    simp only [view, DhcpEngineSpec.restartClient, offers,
      Option.map_none, Option.map_some]
    simp [hi2v, hi1v, hiv, hjv, hi3v, phase]
    rfl

/-- `expireClient`: the stop notice for the lease's address, then the
restart. Room for the notice comes from the lease's reserved slot. -/
theorem expire_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a)
    (hroom : a.outputs.length < c.outputCapacity) (address : U32) :
    ∃ s', Client.expire inst cl einst s e address = ok s' ∧
      Related msg c s' (DhcpEngineSpec.restartClient r
        { a with previousAddress := some (w32 address),
                 outputs := a.outputs ++ [.notice (.stopAddress (w32 address))] } 0) ∧
      Frame msg c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen : xs.length < OUT.val := by
    simpa [view, h.fixed.config.outputCapacity] using hroom
  obtain ⟨q, hpush, hq'⟩ := push_spec (inst := inst) (cl := cl)
    { s with previous_address := some address } xs hq hlen
    (Output.Notice (Notice.StopAddress address))
  let s1 : Client B OFFERS OUT :=
    { s with previous_address := some address, outputs := q }
  have h1 : Related msg c s1
      { view msg s xs with
        previousAddress := some (w32 address)
        outputs := (view msg s xs).outputs ++ [.notice (.stopAddress (w32 address))] } := by
    refine ⟨h.fixed, h.rows,
      xs ++ [Output.Notice (Notice.StopAddress address)], hq', ?_⟩
    simp [s1, view, output, notice, offers]
  have hw1 : Within
      { view msg s xs with
        previousAddress := some (w32 address)
        outputs := (view msg s xs).outputs ++ [.notice (.stopAddress (w32 address))] } := hw
  obtain ⟨s', hs', hr', -, hfr⟩ := restart_spec (inst := inst) (cl := cl) he h1 hw1 0#u64 (by simp)
  refine ⟨s', ?_, by simpa using hr', (Frame.of_eq rfl rfl (Or.inl rfl) : Frame msg c s s1).trans hfr⟩
  unfold Client.expire Client.notice
  simp only [hpush, bind_ok]
  exact hs'

end Client

/-! ## One firing of the mandatory timers -/

/-- A live lease reserves a slot, so a state within its output charge has
room for the expiry notice. -/
theorem room_of_charge {c : DhcpEngineSpec.ClientConfig} {a : DhcpEngineSpec.ClientState}
    {l : DhcpEngineSpec.Lease} (hl : a.lease = some l)
    (hc : DhcpEngineSpec.ClientOutputBound.charge a ≤ c.outputCapacity) :
    a.outputs.length < c.outputCapacity := by
  have : 1 ≤ DhcpEngineSpec.ClientOutputBound.reserved a := by
    simp only [DhcpEngineSpec.ClientOutputBound.reserved, hl, Option.isSome_some, ↓reduceIte]
    split_ifs <;> omega
  unfold DhcpEngineSpec.ClientOutputBound.charge at hc
  omega

theorem lease_address {B : Type} (msg : Received B → DhcpEngineSpec.Message)
    (fb : List DhcpEngineSpec.Parameter) (l : Lease B) :
    (lease msg fb l).configuration.address = w32 l.configuration.address := by
  simp only [lease, configuration]
  split <;> rfl

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- `fire` when no timer is due or the due timer is lease or candidate
expiry: no timer is `ClientPump.done`; expiry is the whole
`ClientTimer.expire` or `ClientTimer.candidateExpire` step. -/
theorem fire_expiry (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a)
    (hstart : s.started_at.val ≤ limit)
    (hcharge : DhcpEngineSpec.ClientOutputBound.charge a ≤ c.outputCapacity)
    (hk : DhcpEngineSpec.timerKind c a = none ∨ DhcpEngineSpec.timerKind c a = some .expire ∨
      DhcpEngineSpec.timerKind c a = some .candidateExpire) :
    ∃ b s', Client.fire inst cl einst s e = ok (b, s') ∧
      ((b = false ∧ s' = s ∧ DhcpEngineSpec.timerKind c a = none) ∨
        (b = true ∧ Frame msg c s s' ∧
          ∃ a', DhcpEngineSpec.ClientTimer c r a a' ∧ Related msg c s' a')) := by
  obtain ⟨t, ht, htk⟩ := timer_spec (inst := inst) (cl := cl) h hstart
  unfold Client.fire
  rw [ht]
  simp only [bind_ok]
  cases t with
  | none =>
    exact ⟨false, s, rfl, Or.inl ⟨rfl, rfl, by simpa using htk.symm⟩⟩
  | some k =>
    cases k with
    | Expire =>
      have hke : DhcpEngineSpec.timerKind c a = some .expire := by simpa [timerKind] using htk.symm
      obtain ⟨l, hl⟩ : ∃ l, a.lease = some l := by
        unfold DhcpEngineSpec.timerKind at hke
        cases hal : a.lease with
        | none => simp [hal] at hke; split_ifs at hke <;> simp_all
        | some l => exact ⟨l, rfl⟩
      obtain ⟨xs, hq, rfl⟩ := h.queue
      obtain ⟨L, hL, rfl⟩ : ∃ L, s.lease = some L ∧
          l = lease msg (s.config.fallback.val.map parameter) L := by
        cases hsl : s.lease with
        | none => simp [view, hsl] at hl
        | some L => exact ⟨L, rfl, by simpa [view, hsl] using hl.symm⟩
      obtain ⟨s', hs', hr', hfr⟩ := expire_spec (inst := inst) (cl := cl) he h hw
        (room_of_charge hl hcharge) L.configuration.address
      refine ⟨true, s', ?_, Or.inr ⟨rfl, hfr, _, DhcpEngineSpec.ClientTimer.expire _ _ hke hl, ?_⟩⟩
      · simp only [hL, bind_ok]
        have hs : ({ s with lease := some L } : Client B OFFERS OUT) = s := by rw [← hL]
        simp only [uncurry_apply_pair]
        rw [hs]
        simp only [hs', bind_ok]
      · simpa [DhcpEngineSpec.expireClient, lease_address] using hr'
    | CandidateExpire =>
      have hkc : DhcpEngineSpec.timerKind c a = some .candidateExpire := by
        simpa [timerKind] using htk.symm
      obtain ⟨s', hs', hr', -, hfr⟩ := restart_spec (inst := inst) (cl := cl) he h hw 0#u64 (by simp)
      refine ⟨true, s', ?_, Or.inr ⟨rfl, hfr, _, DhcpEngineSpec.ClientTimer.candidateExpire _ hkc,
        by simpa using hr'⟩⟩
      cases hsl : s.lease with
      | none =>
        simp only [bind_ok]
        have hs : ({ s with lease := none } : Client B OFFERS OUT) = s := by rw [← hsl]
        simp only [uncurry_apply_pair]
        rw [hs]
        simp only [hs', bind_ok]
      | some L =>
        simp only [bind_ok]
        have hs : ({ s with lease := some L } : Client B OFFERS OUT) = s := by rw [← hsl]
        simp only [uncurry_apply_pair]
        rw [hs]
        simp only [hs', bind_ok]
    | _ =>
      exfalso
      rcases hk with hk | hk | hk <;> rw [hk] at htk <;> simp [timerKind] at htk

end Client

end DhcpClient

#print axioms DhcpClient.fire_expiry
#print axioms DhcpClient.timer_spec
#print axioms DhcpClient.room_spec
