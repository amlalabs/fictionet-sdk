import DhcpClientObligations

/-! # Every lease a realistic run holds fits the machine

`Interface.LeaseFits c l`: the configuration of `l` is what an ACK the
client can receive configures under `c`, and its times are 64-bit
values. The Interface admits `boot (some l)` only for such a lease
(owner decision 1). This file shows that the leases a client itself
makes meet it, so a host that saves one and boots with it later stays in
the domain:

* `ack_lease_fits`: the lease `acceptAck` stores, `fuzzLease` of
  `leaseFrom` with the configuration `configured c m` (RFC 2131 sections
  4.4.1 and 4.4.5), fits when `m` is read from a deliverable payload (so
  its durations are 32-bit seconds, RFC 2132 sections 9.2, 9.11 and 9.12)
  and the request's first send is within 2^61 ms;
* `LeasesFit c s`: the lease, the remembered lease, the candidate and the
  released lease of `s` each fit, and the request's first send is not
  after the clock. Every `ClientTimer`, `ClientPump`, `ClientInputStep`
  of a fitting message, `ClientOperation` of a fitting action and
  `ClientTransition` keeps it, given a clock within 2^61 ms;
* `run_leases_fit`: every state a realistic run (`ClientRealistic`) of
  fitting actions reaches has `LeasesFit`; `run_boot_fits`: booting with
  any of those leases is a fitting action;
* `reached_boot_rust`: the translated side. The host's own call,
  `Client.step` with `Boot (Some L)` for a Rust lease `L` saved from a
  translated client, on any reached translated client of the same
  configuration, is the spec boot with the lease `L` stands for, and is
  taken when the spec has a transition: the Rust step is the spec
  transition the Rust takes.

Everything but `reached_boot_rust` is spec only. -/

namespace DhcpClient

open DhcpEngineSpec
open DhcpEngineSpec.Interface (LeaseFits Deliverable ofWire ClientRealistic ticks tickOf)

/-! ## The lease an ACK makes -/

/-- A duration that is at most 32-bit seconds. -/
def DurFits (d : Option Dhcp.Duration) : Prop := ∀ n, d = some (.seconds n) → n < 2 ^ 32

theorem durFits_wire (w : Dhcp.Message) (code : UInt8) (hk : Dhcp.kindOf code = some .duration) :
    DurFits (w.durationOpt code) := by
  intro n hn
  rw [durationOpt_wordOf w code hk] at hn
  cases hw : wordOf (w.opts code) with
  | none => rw [hw] at hn; cases hn
  | some x =>
    rw [hw] at hn
    simp only [Option.map_some, Option.some.injEq, Dhcp.Duration.ofWord] at hn
    split at hn
    · cases hn
    · cases hn; exact x.toNat_lt

/-- A message read from the wire has 32-bit durations. -/
theorem ofWire_durations {w : Dhcp.Message} {m : Message} (h : ofWire w = some m) :
    DurFits m.leaseTime ∧ DurFits m.renewalTime ∧ DurFits m.rebindingTime := by
  unfold ofWire at h
  cases ht : w.msgType with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨durFits_wire w 51 (by decide), durFits_wire w 58 (by decide),
      durFits_wire w 59 (by decide)⟩

theorem relativeTimer_le {d : Dhcp.Duration} {e : Option Dhcp.Duration} {num den : Nat}
    (hnd : num ≤ den) (hd : DurFits (some d)) (he : DurFits e) :
    ∀ t ∈ relativeTimer d e num den, t ≤ 1000 * 2 ^ 32 := by
  intro t ht
  unfold relativeTimer at ht
  split at ht
  · rename_i n
    simp only [Option.mem_def, Option.some.injEq] at ht
    have := he n rfl
    omega
  · cases ht
  · rename_i n
    simp only [Option.mem_def, Option.some.injEq] at ht
    have hn := hd n rfl
    subst ht
    have h1 : 1000 * n * num / den ≤ 1000 * n := by
      apply Nat.div_le_of_le_mul
      calc 1000 * n * num ≤ 1000 * n * den := Nat.mul_le_mul_left _ hnd
        _ = den * (1000 * n) := Nat.mul_comm _ _
    generalize 1000 * n * num / den = q at h1 ⊢
    omega
  · cases ht

/-- The times of a lease `leaseFrom` makes are at most 2^32 seconds after
its origin. -/
theorem leaseFrom_times {origin : Nat} {m : Message} {l : Lease}
    (h : leaseFrom origin m = some l) (h1 : DurFits m.leaseTime) (h2 : DurFits m.renewalTime)
    (h3 : DurFits m.rebindingTime) :
    l.origin = origin ∧ l.configuration.address = m.yiaddr ∧
      (∀ t ∈ l.t1, t ≤ origin + 1000 * 2 ^ 32) ∧ (∀ t ∈ l.t2, t ≤ origin + 1000 * 2 ^ 32) ∧
      (∀ t ∈ l.expires, t ≤ origin + 1000 * 2 ^ 32) := by
  unfold leaseFrom at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, sv, -, h⟩ := h
  have hdf : DurFits (some d) := hd ▸ h1
  split at h
  · cases h
  · simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro t ht
      simp only [Option.mem_def, Option.map_eq_some_iff] at ht
      obtain ⟨x, hx, rfl⟩ := ht
      have := relativeTimer_le (by decide) hdf h2 x hx
      omega
    · intro t ht
      simp only [Option.mem_def, Option.map_eq_some_iff] at ht
      obtain ⟨x, hx, rfl⟩ := ht
      have := relativeTimer_le (by decide) hdf h3 x hx
      omega
    · intro t ht
      simp only [Option.mem_def, Option.map_eq_some_iff] at ht
      obtain ⟨x, hx, rfl⟩ := ht
      cases d with
      | seconds n =>
        simp only [deadline, Option.some.injEq] at hx
        have := hdf n rfl
        omega
      | infinity => cases hx

/-- `fuzzLease` keeps the configuration and the origin, and moves T1 no
later than T2 and T2 no later than expiry. -/
theorem fuzz_times (m : Message) (r : Entropy) (i : Nat) (l : Lease) (B : Nat)
    (h1 : ∀ t ∈ l.t1, t ≤ B) (h2 : ∀ t ∈ l.t2, t ≤ B) (h3 : ∀ t ∈ l.expires, t ≤ B) :
    (fuzzLease m r i l).configuration = l.configuration ∧ (fuzzLease m r i l).origin = l.origin ∧
      (∀ t ∈ (fuzzLease m r i l).t1, t ≤ B) ∧ (∀ t ∈ (fuzzLease m r i l).t2, t ≤ B) ∧
      (∀ t ∈ (fuzzLease m r i l).expires, t ≤ B) := by
  unfold fuzzLease
  split
  · rename_i t1 t2 ends ht1 ht2 he
    have b1 := h1 t1 (by simp [ht1])
    have b2 := h2 t2 (by simp [ht2])
    have b3 := h3 ends (by simp [he])
    have hfz : (if (min (t2 - t1) (ends - t2) / 4 == 0) = true then 0 else
        (r.bounded i (min (t2 - t1) (ends - t2) / 4 - 1)).val) ≤
        min (t2 - t1) (ends - t2) / 4 := by
      split
      · omega
      · have := (r.bounded i (min (t2 - t1) (ends - t2) / 4 - 1)).isLt
        omega
    refine ⟨rfl, rfl, ?_, ?_, h3⟩
    · intro t ht
      simp only [Option.mem_def, Option.some.injEq] at ht
      subst ht
      split <;> omega
    · intro t ht
      simp only [Option.mem_def, Option.some.injEq] at ht
      subst ht
      split <;> omega
  · exact ⟨rfl, rfl, h1, h2, h3⟩

/-- The lease `acceptAck` stores from an ACK read from a deliverable
payload, with the request's first send within 2^61 ms, fits. -/
theorem ack_lease_fits (c : ClientConfig) (r : Entropy) (i : Nat) {origin : Nat} {m : Message}
    {l : Lease} (hm : ∃ b w, Deliverable b w ∧ ofWire w = some m) (ho : origin ≤ 2 ^ 61)
    (hl : leaseFrom origin m = some l) :
    LeaseFits c (fuzzLease m r i { l with configuration := configured c m }) := by
  obtain ⟨b, w, hd, hw⟩ := hm
  obtain ⟨d1, d2, d3⟩ := ofWire_durations hw
  obtain ⟨hor, -, t1, t2, te⟩ := leaseFrom_times hl d1 d2 d3
  obtain ⟨hc, hog, f1, f2, f3⟩ := fuzz_times m r i { l with configuration := configured c m }
    (origin + 1000 * 2 ^ 32) t1 t2 te
  refine ⟨⟨b, w, m, m.yiaddr, hd, hw, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hc]
  · rw [hog]; simp only; omega
  · intro t ht; have := f1 t ht; omega
  · intro t ht; have := f2 t ht; omega
  · intro t ht; have := f3 t ht; omega

/-! ## The leases a state holds -/

/-- A slot holds no lease or one that fits. -/
def SlotFits (c : ClientConfig) (o : Option Lease) : Prop := ∀ l, o = some l → LeaseFits c l

theorem slot_none (c : ClientConfig) : SlotFits c none := fun _ h => by cases h

theorem slot_some {c : ClientConfig} {l : Lease} (h : LeaseFits c l) : SlotFits c (some l) :=
  fun _ e => by cases e; exact h

/-- Every lease the state holds fits, and the request's first send is not
after the clock. -/
structure LeasesFit (c : ClientConfig) (s : ClientState) : Prop where
  lease : SlotFits c s.lease
  remembered : SlotFits c s.remembered
  candidate : SlotFits c (s.candidate.map (·.lease))
  releasing : SlotFits c s.releasing
  requested : s.requestAt ≤ s.now

theorem leasesFit_start (c : ClientConfig) : LeasesFit c {} :=
  ⟨slot_none c, slot_none c, slot_none c, slot_none c, Nat.le_refl _⟩

section Steps

variable {c : ClientConfig} {r : Entropy} {s t : ClientState}

/-- `t` holds the same leases as `s`, and its request is not after its
clock. -/
theorem LeasesFit.frame (h : LeasesFit c s) (hl : t.lease = s.lease)
    (hr : t.remembered = s.remembered) (hc : t.candidate = s.candidate)
    (hrel : t.releasing = s.releasing) (hq : t.requestAt ≤ t.now) : LeasesFit c t :=
  ⟨hl ▸ h.lease, hr ▸ h.remembered, hc ▸ h.candidate, hrel ▸ h.releasing, hq⟩

theorem fit_restart (h : LeasesFit c s) (d : Nat) : LeasesFit c (restartClient r s d) :=
  ⟨slot_none c, slot_none c, slot_none c, h.releasing, h.requested⟩

theorem fit_expire (h : LeasesFit c s) (l : Lease) : LeasesFit c (expireClient r s l) :=
  ⟨slot_none c, slot_none c, slot_none c, h.releasing, h.requested⟩

theorem fit_start (h : LeasesFit c s) : LeasesFit c (startClient c r s) := by
  unfold startClient
  split
  · exact h.frame rfl rfl rfl rfl (Nat.le_refl _)
  · exact ⟨h.lease, slot_none c, h.candidate, h.releasing, Nat.le_refl _⟩

theorem fit_choose (h : LeasesFit c s) (o : Message) : LeasesFit c (chooseOffer c r s o) :=
  h.frame rfl rfl rfl rfl h.requested

theorem fit_retry (h : LeasesFit c s) : LeasesFit c (retryClient c r s) := by
  have hreq : (if c.retransmissionIdentifiers == .reuse then s.requestAt else s.now) ≤ s.now := by
    split
    · exact h.requested
    · exact Nat.le_refl _
  unfold retryClient
  dsimp only
  split <;> exact h.frame rfl rfl rfl rfl hreq

theorem fit_giveUp (h : LeasesFit c s) : LeasesFit c (giveUpClient c r s) := by
  unfold giveUpClient
  split
  · exact h.frame rfl rfl rfl rfl h.requested
  · split
    · split
      · exact ⟨slot_some (h.remembered _ (by assumption)), h.remembered, h.candidate, h.releasing,
          h.requested⟩
      · exact ⟨slot_none c, slot_none c, slot_none c, h.releasing, h.requested⟩
    · exact ⟨slot_none c, slot_none c, slot_none c, h.releasing, h.requested⟩

theorem fit_renewal (h : LeasesFit c s) (l : Lease) (b : Bool) :
    LeasesFit c (beginRenewal c r s l b) :=
  h.frame rfl rfl rfl rfl (Nat.le_refl _)

/-- Every timer step keeps `LeasesFit`. -/
theorem fit_timer (h : LeasesFit c s) (ht : ClientTimer c r s t) : LeasesFit c t := by
  cases ht with
  | expire l => exact fit_expire h l
  | candidateExpire => exact fit_restart h 0
  | renew l => exact fit_renewal h l false
  | rebind l => exact fit_renewal h l true
  | choose o => exact fit_choose h o
  | rejectOffers =>
    exact fit_retry (s := { s with offers := [], chooseAt := none })
      (h.frame rfl rfl rfl rfl h.requested)
  | start => exact fit_start h
  | retry => exact fit_retry h
  | giveUp => exact fit_giveUp h

theorem fit_pump (h : LeasesFit c s) (hp : ClientPump c r s t) : LeasesFit c t := by
  induction hp with
  | done => exact h
  | full => exact h
  | step ht _ ih => exact ih (fit_timer h ht)

/-- Every input step of a message read from a deliverable payload keeps
`LeasesFit`, with the clock within 2^61 ms. -/
theorem fit_input {m : Message} (h : LeasesFit c s) (hn : s.now ≤ 2 ^ 61)
    (hm : ∃ b w, Deliverable b w ∧ ofWire w = some m) (hi : ClientInputStep c r s m t) :
    LeasesFit c t := by
  cases hi with
  | discard => exact h
  | offer => exact h.frame rfl rfl rfl rfl h.requested
  | inform => exact h.frame rfl rfl rfl rfl h.requested
  | nak => exact ⟨slot_none c, slot_none c, slot_none c, h.releasing, h.requested⟩
  | ack l _ _ _ _ hl =>
    have hfit := ack_lease_fits c r s.entropyIndex hm (h.requested.trans hn) hl
    unfold acceptAck
    split
    · split
      · exact fit_expire h _
      · exact fit_restart h 0
    · dsimp only
      split
      · exact ⟨h.lease, h.remembered, slot_some hfit, h.releasing, h.requested⟩
      · exact ⟨slot_some hfit, h.remembered, slot_none c, h.releasing, h.requested⟩

/-- `bootClient` with a saved lease that fits keeps `LeasesFit`. -/
theorem fit_boot (h : LeasesFit c s) {saved : Option Lease} (hs : SlotFits c saved) :
    LeasesFit c (bootClient r s saved) := by
  unfold bootClient
  cases saved with
  | none => exact ⟨slot_none c, slot_none c, slot_none c, h.releasing, h.requested⟩
  | some l =>
    simp only []
    split
    · exact ⟨slot_none c, slot_none c, slot_none c, h.releasing, h.requested⟩
    · exact ⟨slot_none c, slot_some (hs l rfl), slot_none c, h.releasing, h.requested⟩

/-- Every operation of a fitting action keeps `LeasesFit`, with the clock
before it within 2^61 ms. -/
theorem fit_operation (hpos : ∀ k w, 0 < c.retry k w) {x : ClientAction}
    {o : ClientObservation} (h : LeasesFit c s) (hn : s.now ≤ 2 ^ 61) (hf : x.Fits c)
    (hop : ClientOperation c r s x o t) : LeasesFit c t := by
  cases hop with
  | tick hadv =>
    obtain ⟨hp⟩ := hadv
    have hq := h.requested
    refine fit_pump ?_ hp
    exact h.frame rfl rfl rfl rfl (by dsimp only; omega)
  | receive hp _ hi =>
    rw [← (pump_moves hpos hp).1] at hn
    exact fit_input (fit_pump h hp) hn hf hi
  | fullReceive hp _ => exact fit_pump h hp
  | clear hp hc _ _ =>
    have h1 := fit_pump h hp
    exact ⟨slot_some (h1.candidate _ (by rw [hc]; rfl)), slot_none c, slot_none c, h1.releasing,
      h1.requested⟩
  | conflict hp _ _ _ =>
    have h1 := fit_pump h hp
    exact ⟨slot_none c, slot_none c, slot_none c, h1.releasing, h1.requested⟩
  | fullProbe hp _ _ _ => exact fit_pump h hp
  | staleProbe hp _ => exact fit_pump h hp
  | boot hp _ _ => exact fit_boot (fit_pump h hp) (fun l e => by cases e; exact hf)
  | changed hp _ =>
    have h1 := fit_pump h hp
    refine fit_boot ?_ h1.lease
    exact ⟨slot_none c, h1.remembered, h1.candidate, h1.releasing, h1.requested⟩
  | inform hp _ _ _ =>
    have h1 := fit_pump h hp
    exact h1.frame rfl rfl rfl rfl (Nat.le_refl _)
  | early hp _ _ _ => exact fit_renewal (fit_pump h hp) _ false
  | release hp hl _ =>
    have h1 := fit_pump h hp
    exact ⟨slot_none c, slot_none c, slot_none c, slot_some (h1.lease _ hl), h1.requested⟩
  | busy hp _ => exact fit_pump h hp
  | drainEmpty => exact h
  | drain => exact h.frame rfl rfl rfl rfl h.requested

theorem fit_transition (hpos : ∀ k w, 0 < c.retry k w) {x : ClientAction}
    {o : ClientObservation} (h : LeasesFit c s) (hn : s.now ≤ 2 ^ 61) (hf : x.Fits c)
    (ht : ClientTransition c r s x o t) : LeasesFit c t := by
  obtain ⟨hop, hp⟩ := ht
  exact fit_pump (fit_operation hpos h hn hf hop) hp

end Steps

/-- Every state a realistic run of fitting actions reaches holds only
leases that fit. -/
theorem run_leases_fit {c : ClientConfig} {r : Entropy} {acts : List ClientAction}
    {os : List ClientObservation} {s : ClientState} (hr : ClientRun c r acts os s)
    (hf : ∀ x ∈ acts, x.Fits c) (hreal : ClientRealistic acts) : LeasesFit c s := by
  induction hr with
  | nil => exact leasesFit_start c
  | append hr0 ht ih =>
    rename_i acts0 _ s0 _ x _
    have hreal0 : ClientRealistic acts0 := by
      obtain ⟨hl, hk⟩ := hreal
      refine ⟨by simp at hl; omega, ?_⟩
      rw [ticks_append] at hk
      omega
    have h0 := ih (fun y hy => hf y (List.mem_append_left _ hy)) hreal0
    have hn : s0.now ≤ 2 ^ 61 := by rw [run_clock hr0]; exact hreal0.2
    exact fit_transition (retry_pos (run_sound hr0)) h0 hn (hf x (List.mem_append_right _ (List.mem_singleton_self x))) ht

/-- After a realistic run of fitting actions, booting with any lease the
client holds (bound, remembered, candidate or released) is a fitting
action: a host that saves such a lease and reboots with it stays in the
domain. -/
theorem run_boot_fits {c : ClientConfig} {r : Entropy} {acts : List ClientAction}
    {os : List ClientObservation} {s : ClientState} (hr : ClientRun c r acts os s)
    (hf : ∀ x ∈ acts, x.Fits c) (hreal : ClientRealistic acts) {l : Lease}
    (hl : s.lease = some l ∨ s.remembered = some l ∨ s.candidate.map (·.lease) = some l ∨
      s.releasing = some l) :
    (ClientAction.command (.boot (some l))).Fits c := by
  have h := run_leases_fit hr hf hreal
  rcases hl with hl | hl | hl | hl
  · exact h.lease l hl
  · exact h.remembered l hl
  · exact h.candidate l hl
  · exact h.releasing l hl

/-- The Rust side of a saved lease. A translated client `s` of the
configuration `c` holds a Rust lease `L` (in any slot); a host saves it
and later calls the translated `Client.step` with `Boot (Some L)` on any
reached translated client `s2` of the same configuration (the same client
later, or a new one after a reboot), with any entropy. That call, the
one the host makes, stands for the spec boot with `leaseOf s L` (the
spec lease `s` holds, since both clients keep `c`'s fallback
parameters), and whenever the spec has a transition for that boot the
call is taken: its observation stands for a spec one, the step is the
`ClientTransitionFirst` the Rust takes to the view of the new client, and
the new client is reached by the run with the boot appended. Nothing
about where `L` sits in `s` is needed. The boot's admission by the
Interface (`Fits`, for `Reachable.step`) is `run_boot_fits`. -/
theorem reached_boot_rust {OFFERS OUT OFFERS2 OUT2 : Aeneas.Std.Usize} {c : ClientConfig}
    {r r2 : Entropy}
    {s : fictionet_engine_dhcp.Client (Aeneas.Std.Slice Aeneas.Std.U8) OFFERS OUT}
    {a : ClientState} {acts : List ClientAction} {os : List ClientObservation}
    (hr : Reached Examples.readSlice c r s a acts os)
    (L : fictionet_engine_dhcp.Lease (Aeneas.Std.Slice Aeneas.Std.U8))
    {s2 : fictionet_engine_dhcp.Client (Aeneas.Std.Slice Aeneas.Std.U8) OFFERS2 OUT2}
    {a2 : ClientState} {acts2 : List ClientAction} {os2 : List ClientObservation}
    (hr2 : Reached Examples.readSlice c r2 s2 a2 acts2 os2)
    (hw : ClientWithin a2
      (fictionet_engine_dhcp.Action.Command (.Boot (some L)) :
        fictionet_engine_dhcp.Action (Aeneas.Std.Slice Aeneas.Std.U8)))
    (hen : ∃ o t,
      ClientTransition c r2 a2 (.command (.boot (some (leaseOf Examples.readSlice s L)))) o t) :
    ∃ o s', fictionet_engine_dhcp.Client.step Examples.sliceRef Examples.sliceClone
        (specEntropy r2) s2 () (.Command (.Boot (some L))) = .ok (o, s') ∧
      ∃ ob, obs Examples.readSlice s2 o = some ob ∧
      ClientTransitionFirst c r2 a2 (.command (.boot (some (leaseOf Examples.readSlice s L)))) ob
        (viewOf OFFERS2 OUT2 c (some s')) ∧
      Reached Examples.readSlice c r2 s' (viewOf OFFERS2 OUT2 c (some s'))
        (acts2 ++ [.command (.boot (some (leaseOf Examples.readSlice s L)))]) (os2 ++ [ob]) := by
  have hlease : leaseOf Examples.readSlice s2 L = leaseOf Examples.readSlice s L := by
    simp only [leaseOf, ← hr.related.fixed.fallback, ← hr2.related.fixed.fallback]
  have hact : act Examples.readSlice s2
      (fictionet_engine_dhcp.Action.Command (.Boot (some L)) :
        fictionet_engine_dhcp.Action (Aeneas.Std.Slice Aeneas.Std.U8)) =
      .command (.boot (some (leaseOf Examples.readSlice s L))) := by
    simp only [act, command, Option.map_some, hlease]
  obtain ⟨o, s', hs, -, -, hres⟩ := client_step Examples.slice_bytes Examples.slice_faithful
    (specEntropy_rel r2) hr2 (.Command (.Boot (some L))) (fun _ h => by cases h) hw
  rw [hact] at hres
  rcases hres with ⟨ob, a', hob, ht, hr'⟩ | ⟨-, -, hn⟩
  · have hv := viewOf_related (OFFERS := OFFERS2) (OUT := OUT2) hr'.related
    exact ⟨o, s', hs, ob, hob, hv ▸ ht, hv ▸ hr'⟩
  · obtain ⟨o', t, ht⟩ := hen
    exact absurd ht (hn o' t)

end DhcpClient

#print axioms DhcpClient.ack_lease_fits
#print axioms DhcpClient.run_leases_fit
#print axioms DhcpClient.run_boot_fits
#print axioms DhcpClient.reached_boot_rust
