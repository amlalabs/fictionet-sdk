import DhcpEngineSpec.DurationRange

/-! RFC 2131 sections 3.3 and 4.3.2, RFC 2132 section 9.2: a server's
own bindings expire less than 2^32 seconds after its clock
(`Interface.ExpiriesFit`). Every expiry a server writes (`commitBinding`,
`ackExpiry`) is a commit time plus a committed lease time, `deadline s.now
d`, or an existing binding's own expiry that a renewal keeps; a committed
lease time is a configured duration, a requested one, or the seconds left
of an existing binding (`AckDuration`), each of 32 bits; the clock only
grows. So every step of the spec keeps the bound, every run
from a database within it stays within it, and every database the run
asks storage to persist is within it at the clock it was written and at
any later restart clock. -/

namespace DhcpEngineSpec.ServerExpiries

open Interface (ExpiriesFit DurationFits)
open Dhcp (Duration)

/-- The configured lease durations are 32-bit seconds: every pool's
default and maximum lease, and every per-client duration
(`ServerConfig.Fits` gives them, `fits_leaseDurations`). -/
def LeaseDurationsFit (c : ServerConfig) : Prop :=
  (∀ p ∈ c.pools, DurationFits p.defaultLease ∧ DurationFits p.maximumLease) ∧
  ∀ e ∈ c.clientLeaseDurations, DurationFits e.2

/-- A received message's requested lease time is 32-bit seconds
(`ServerAction.Fits` gives it, `fits_leaseFits`: a lease time read from
the wire is a four-octet value). -/
def LeaseFits : ServerAction → Prop
  | .receive r => ∀ d ∈ r.message.leaseTime, DurationFits d
  | _ => True

/-- Every durable write the queue holds, or holds back until storage
completes, is within the bound at the current clock. -/
def PersistsFit (s : ServerState) : Prop :=
  ∀ bs u, ServerOutput.persist bs u ∈ s.outputs ++ s.afterStored → ExpiriesFit s.now bs

theorem fits_leaseDurations {c : ServerConfig} (h : c.Fits) : LeaseDurationsFit c := by
  obtain ⟨_, _, hp, _, _, _, _, _, _, _, _, _, _, _, _, _, hd, _⟩ := h
  exact ⟨fun p hm => ⟨(hp p hm).2.1, (hp p hm).2.2.1⟩, fun e he => (hd e he).2⟩

theorem fits_leaseFits {x : ServerAction} (h : x.Fits) : LeaseFits x := by
  cases x with
  | receive r =>
    obtain ⟨_, w, _, hw⟩ := h
    intro d hd
    simp only [Interface.ofWire, Option.map_eq_some_iff] at hw
    obtain ⟨_, _, hm⟩ := hw
    rw [← hm] at hd
    have hv := DurationRange.lease_option_valid (wire := w) (duration := d) hd
    cases d with
    | seconds n =>
      simp only [wireDuration, decide_eq_true_eq] at hv
      show n < 2 ^ 32
      omega
    | infinity => trivial
  | _ => trivial

/-- The bound is weaker at a later clock. -/
theorem expiriesFit_mono {now now' : Nat} {bs : List Binding} (hle : now ≤ now')
    (h : ExpiriesFit now bs) : ExpiriesFit now' bs := by
  intro b hb t ht
  have := h b hb t ht
  omega

/-- A list whose bindings each have an expiry of a binding of a list
within the bound is within it. -/
theorem expiriesFit_of_expires {now : Nat} {bs bs' : List Binding}
    (h : ExpiriesFit now bs) (hs : ∀ b ∈ bs', ∃ b0 ∈ bs, b.expires = b0.expires) :
    ExpiriesFit now bs' := by
  intro b hb t ht
  obtain ⟨b0, hb0, he⟩ := hs b hb
  exact h b0 hb0 t (he ▸ ht)

/-- Marking bindings inactive keeps the bound. -/
theorem expiriesFit_map_active {now : Nat} {bs : List Binding} (f : Binding → Bool)
    (h : ExpiriesFit now bs) :
    ExpiriesFit now (bs.map fun b => if f b then { b with active := false } else b) := by
  apply expiriesFit_of_expires h
  intro b hb
  simp only [List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  refine ⟨b0, hb0, ?_⟩
  split <;> rfl

/-- `serverTick` keeps the bound: it changes no expiry and the clock only
grows. -/
theorem expiriesFit_serverTick {s : ServerState} (h : ExpiriesFit s.now s.bindings)
    (ms : Nat) : ExpiriesFit (serverTick s ms).now (serverTick s ms).bindings := by
  have hm := expiriesFit_map_active (fun b => reached (s.now + ms) b.expires) h
  exact expiriesFit_mono (by simp [serverTick]) hm

theorem persistsFit_serverTick {s : ServerState} (h : PersistsFit s) (ms : Nat) :
    PersistsFit (serverTick s ms) := by
  intro bs u hm
  exact expiriesFit_mono (by simp [serverTick]) (h bs u hm)

/-- A seconds count below 2^32 commits an expiry within the bound. -/
theorem deadline_fits {now : Nat} {d : Duration} (h : DurationFits d) :
    ∀ t ∈ deadline now d, t < now + 2 ^ 32 * 1000 := by
  intro t ht
  cases d with
  | seconds n =>
    simp only [deadline, Option.mem_def, Option.some.injEq] at ht
    have : n < 2 ^ 32 := h
    omega
  | infinity => simp [deadline] at ht

/-- The seconds left of a binding within the bound are 32-bit seconds. -/
theorem remaining_fits {now : Nat} {b : Binding}
    (h : ∀ t ∈ b.expires, t < now + 2 ^ 32 * 1000) : DurationFits (remaining now b.expires) := by
  cases he : b.expires with
  | none => trivial
  | some t =>
    have := h t (by simp [he])
    show (t - now) / 1000 < 2 ^ 32
    omega

/-- The lease policy gives 32-bit seconds. -/
theorem policyDuration_fits {c : ServerConfig} {m : Message} {p : Pool}
    (hc : LeaseDurationsFit c) (hp : p ∈ c.pools) (hm : ∀ d ∈ m.leaseTime, DurationFits d) :
    DurationFits (policyDuration c m p) := by
  unfold policyDuration
  cases hf : c.clientLeaseDurations.find? (fun x => x.1 == clientKey m) with
  | some e =>
    simp only [Option.map_some]
    exact hc.2 e (List.mem_of_find?_eq_some hf)
  | none =>
    simp only [Option.map_none]
    cases hl : m.leaseTime with
    | none => exact (hc.1 p hp).1
    | some wanted =>
      simp only
      split
      · exact (hc.1 p hp).1
      · split
        · exact hm wanted (by simp [hl])
        · exact (hc.1 p hp).2

/-- A committed lease time `AckDuration` allows is 32-bit seconds. -/
theorem ackDuration_fits {c : ServerConfig} {s : ServerState} {m : Message} {pool : Nat}
    {advertised committed : Duration} (hc : LeaseDurationsFit c)
    (hm : ∀ d ∈ m.leaseTime, DurationFits d) (hs : ExpiriesFit s.now s.bindings)
    (h : AckDuration c s m pool advertised committed) : DurationFits committed := by
  rcases h.2.2 with hp | ⟨b, hb, _, rfl⟩
  · cases hq : c.pools[pool]? with
    | none => simp [hq] at hp
    | some p =>
      simp only [hq] at hp
      rw [hp]
      exact policyDuration_fits hc (List.mem_of_getElem? hq) hm
  · exact remaining_fits (hs b (List.mem_of_find?_eq_some hb))

/-- The expiry an ACK commits is within the bound: a deadline from now of
a 32-bit committed lease time, or an existing binding's own expiry. -/
theorem ackExpiry_fits {c : ServerConfig} {s : ServerState} {m : Message} {pool : Nat}
    {committed : Duration} (hd : DurationFits committed) (hs : ExpiriesFit s.now s.bindings) :
    ∀ t ∈ ackExpiry c s m pool committed, t < s.now + 2 ^ 32 * 1000 := by
  unfold ackExpiry
  split
  · split
    · exact deadline_fits hd
    · split
      · next b hb => exact hs b (List.mem_of_find?_eq_some hb)
      · exact deadline_fits hd
  · exact deadline_fits hd

/-- `commitBinding` with an expiry within the bound keeps the bound. -/
theorem expiriesFit_commitBinding {s : ServerState} {request reply : Message} {pool : Nat}
    {e : Option Nat} {dest : Dest} (he : ∀ t ∈ e, t < s.now + 2 ^ 32 * 1000)
    (hs : ExpiriesFit s.now s.bindings) :
    ExpiriesFit (commitBinding s request reply pool e dest).now
      (commitBinding s request reply pool e dest).bindings := by
  intro b hb t ht
  simp only [commitBinding, List.mem_cons, List.mem_filter] at hb ⊢
  rcases hb with rfl | ⟨hb, _⟩
  · exact he t ht
  · exact hs b hb t ht

theorem persistsFit_commitBinding {s : ServerState} {request reply : Message} {pool : Nat}
    {e : Option Nat} {dest : Dest} (he : ∀ t ∈ e, t < s.now + 2 ^ 32 * 1000)
    (hs : ExpiriesFit s.now s.bindings)
    (hp : PersistsFit s) : PersistsFit (commitBinding s request reply pool e dest) := by
  intro bs u hm
  simp only [commitBinding, List.mem_append, List.mem_singleton,
    ServerOutput.persist.injEq, reduceCtorEq, or_false] at hm
  rcases hm with hm | ⟨rfl, _⟩
  · exact hp bs u (List.mem_append.mpr (.inl hm))
  · exact expiriesFit_commitBinding (request := request) (reply := reply) (pool := pool)
      (dest := dest) he hs

theorem expiriesFit_quarantine {s : ServerState} {a : Dhcp.IPv4} {catalog : List Dhcp.IPv4}
    {client : Option ClientKey} (hs : ExpiriesFit s.now s.bindings) :
    ExpiriesFit (quarantine s a catalog client).now (quarantine s a catalog client).bindings := by
  cases client with
  | none => exact hs
  | some key => exact expiriesFit_map_active (fun b => b.address == a && b.key == key) hs

theorem persistsFit_quarantine {s : ServerState} {a : Dhcp.IPv4} {catalog : List Dhcp.IPv4}
    {client : Option ClientKey} (hs : ExpiriesFit s.now s.bindings) (hp : PersistsFit s) :
    PersistsFit (quarantine s a catalog client) := by
  intro bs u hm
  have hq := expiriesFit_quarantine (a := a) (catalog := catalog) (client := client) hs
  simp only [quarantine, List.mem_append, List.mem_singleton,
    ServerOutput.persist.injEq, reduceCtorEq, or_false] at hm hq
  rcases hm with hm | ⟨rfl, _⟩
  · exact hp bs u (List.mem_append.mpr (.inl hm))
  · exact hq

theorem expiriesFit_serverRelease {s : ServerState} {m : Message}
    (hs : ExpiriesFit s.now s.bindings) :
    ExpiriesFit (serverRelease s m).now (serverRelease s m).bindings :=
  expiriesFit_map_active (fun b => b.key == clientKey m && b.address == m.ciaddr) hs

theorem persistsFit_serverRelease {s : ServerState} {m : Message}
    (hs : ExpiriesFit s.now s.bindings) (hp : PersistsFit s) :
    PersistsFit (serverRelease s m) := by
  intro bs u hm
  have hr := expiriesFit_serverRelease (m := m) hs
  simp only [serverRelease, List.mem_append, List.mem_singleton,
    ServerOutput.persist.injEq, reduceCtorEq, or_false] at hm hr
  rcases hm with hm | ⟨rfl, _⟩
  · exact hp bs u (List.mem_append.mpr (.inl hm))
  · exact hr

theorem persistsFit_recordOffer {c : ServerConfig} {s : ServerState} {request reply : Message}
    {pool : Nat} {dest : Dest} (hp : PersistsFit s) :
    PersistsFit (recordOffer c s request reply pool dest) := by
  intro bs u hm
  simp only [recordOffer, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hm
  exact hp bs u (List.mem_append.mpr hm)

/-- Both bounds at a state. -/
def Fit (s : ServerState) : Prop := ExpiriesFit s.now s.bindings ∧ PersistsFit s

theorem receive_fit {c : ServerConfig} {r : Entropy} {s t : ServerState} {x : Received}
    (hc : LeaseDurationsFit c) (hm : ∀ d ∈ x.message.leaseTime, DurationFits d)
    (step : ServerReceive c r s x t) (h : Fit s) : Fit t ∧ s.now = t.now := by
  obtain ⟨hs, hp⟩ := h
  cases step with
  | acknowledge pool _ _ _ _ _ _ _ _ _ _ hd =>
    have he := ackExpiry_fits (c := c) (m := x.message) (pool := pool) (ackDuration_fits hc hm hs hd) hs
    exact ⟨⟨expiriesFit_commitBinding he hs, persistsFit_commitBinding he hs hp⟩, rfl⟩
  | discoverOffer => exact ⟨⟨hs, persistsFit_recordOffer hp⟩, rfl⟩
  | decline => exact ⟨⟨expiriesFit_quarantine hs, persistsFit_quarantine hs hp⟩, rfl⟩
  | release => exact ⟨⟨expiriesFit_serverRelease hs, persistsFit_serverRelease hs hp⟩, rfl⟩
  | allocationFull | administrative | unknownSubnet | discoverShortLease | requestSilent
    | requestShortLease | declineUnnamed | informUnrepresentable | inconsistentInform
    | serverMessage | otherServer => exact ⟨⟨hs, hp⟩, rfl⟩
  | discoverEmpty | discoverProbe | negative | inform =>
    refine ⟨⟨hs, ?_⟩, rfl⟩
    intro bs u hm'
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hm'
    exact hp bs u (List.mem_append.mpr hm')

theorem probe_fit {c : ServerConfig} {r : Entropy} {s t : ServerState} {a : Dhcp.IPv4}
    {result : ProbeResult} (step : ServerProbe c r s a result t) (h : Fit s) :
    Fit t ∧ s.now = t.now := by
  obtain ⟨hs, hp⟩ := h
  cases step with
  | conflict => exact ⟨⟨expiriesFit_quarantine hs, persistsFit_quarantine hs hp⟩, rfl⟩
  | clear => exact ⟨⟨hs, persistsFit_recordOffer hp⟩, rfl⟩
  | allocationFull | stale | allocated => exact ⟨⟨hs, hp⟩, rfl⟩

/-- Every step of the spec keeps both bounds, and the clock only grows:
from a state whose bindings expire less than 2^32 seconds ahead, a
transition on an action whose requested lease fits, under a configuration
whose lease durations fit, reaches such a state again. -/
theorem transition_fit {c : ServerConfig} {r : Entropy} {s t : ServerState}
    {x : ServerAction} {o : ServerObservation} (hc : LeaseDurationsFit c) (hx : LeaseFits x)
    (step : ServerTransition c r s x o t) (h : Fit s) : Fit t ∧ s.now ≤ t.now := by
  cases step with
  | tick =>
    exact ⟨⟨expiriesFit_serverTick h.1 _, persistsFit_serverTick h.2 _⟩,
      by simp [serverTick]⟩
  | receive receive _ _ =>
    have h0 : Fit (serverTick s 0) := ⟨expiriesFit_serverTick h.1 0, persistsFit_serverTick h.2 0⟩
    have := receive_fit hc hx receive h0
    exact ⟨this.1, by rw [← this.2]; simp [serverTick]⟩
  | probe _ _ probe =>
    have h0 : Fit (serverTick s 0) := ⟨expiriesFit_serverTick h.1 0, persistsFit_serverTick h.2 0⟩
    have := probe_fit probe h0
    exact ⟨this.1, by rw [← this.2]; simp [serverTick]⟩
  | busyReceive | busyProbe | fullReceive | fullProbe | drainEmpty => exact ⟨h, le_refl _⟩
  | stored =>
    refine ⟨⟨h.1, fun bs u hm => h.2 bs u ?_⟩, le_refl _⟩
    simpa using hm
  | drain _ rest queue _ =>
    refine ⟨⟨h.1, fun bs u hm => h.2 bs u ?_⟩, le_refl _⟩
    simp only [List.mem_append] at hm
    simp only [queue, List.mem_append, List.mem_cons]
    tauto
  | drainStore _ _ rest queue _ =>
    refine ⟨⟨h.1, fun bs u hm => h.2 bs u ?_⟩, le_refl _⟩
    simp only [List.mem_append] at hm
    simp only [queue, List.mem_append, List.mem_cons]
    tauto

/-- A durable write the spec drains is within the bound at the clock of
the state that drains it. -/
theorem drained_fit {c : ServerConfig} {r : Entropy} {s t : ServerState}
    {x : ServerAction} {bs : List Binding} {u : List Dhcp.IPv4}
    (step : ServerTransition c r s x (.output (some (.persist bs u))) t) (h : Fit s) :
    ExpiriesFit s.now bs := by
  cases step with
  | drain _ _ queue ordinary => exact absurd rfl (ordinary bs u)
  | drainStore _ _ _ queue _ => exact h.2 bs u (by simp [queue])

/-- A run from a restored database within the bound keeps it: under a
configuration whose lease durations fit and with actions whose requested
leases fit, the run's state is within the bound, every durable write it
holds is too, every durable write it drained is within the bound at the
run's clock, and the clock never went back. -/
theorem run_fit {c : ServerConfig} {r : Entropy} {now : Nat} {committed : List Binding}
    {unavailable : List Dhcp.IPv4} {actions : List ServerAction}
    {observations : List ServerObservation} {s : ServerState} (hc : LeaseDurationsFit c)
    (hdb : ExpiriesFit now committed) (hx : ∀ x ∈ actions, LeaseFits x)
    (run : ServerRun c r now committed unavailable actions observations s) :
    Fit s ∧ now ≤ s.now ∧
      ∀ bs u, ServerObservation.output (some (.persist bs u)) ∈ observations →
        ExpiriesFit s.now bs := by
  induction run with
  | nil =>
    refine ⟨⟨?_, ?_⟩, by simp [serverInitial, serverTick], by simp⟩
    · exact expiriesFit_serverTick (s := { now, bindings := committed, unavailable }) hdb 0
    · intro bs u hm
      simp [serverInitial, serverTick] at hm
  | @append acts obs s0 t a o _ step ih =>
    obtain ⟨hs, hle, hobs⟩ := ih (fun x hm => hx x (List.mem_append_left _ hm))
    obtain ⟨ht, hst⟩ := transition_fit hc (hx a (by simp)) step hs
    refine ⟨ht, Nat.le_trans hle hst, ?_⟩
    intro bs u hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact expiriesFit_mono hst (hobs bs u hm)
    · exact expiriesFit_mono hst (drained_fit step hs)

/-- The same from the machine domain (decision 1): a fitting
configuration, a restored database that fits (`DatabaseFits`), and
fitting actions. Every database the run asks storage to persist is then
within the bound at every later clock, so a restart from it at a clock no
earlier than the run's meets `ExpiriesFit` (the `DatabaseFits` conjunct). -/
theorem run_fit_of_fits {c : ServerConfig} {r : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List Dhcp.IPv4} {actions : List ServerAction}
    {observations : List ServerObservation} {s : ServerState} (hc : c.Fits)
    (hdb : Interface.DatabaseFits now committed unavailable)
    (hx : ∀ x ∈ actions, x.Fits)
    (run : ServerRun c r now committed unavailable actions observations s) :
    ExpiriesFit s.now s.bindings ∧
      ∀ bs u, ServerObservation.output (some (.persist bs u)) ∈ observations →
        ∀ later, s.now ≤ later → ExpiriesFit later bs := by
  obtain ⟨hs, _, hobs⟩ :=
    run_fit (fits_leaseDurations hc) hdb.2.2.2.2 (fun x hm => fits_leaseFits (hx x hm)) run
  exact ⟨hs.1, fun bs u hm later hle => expiriesFit_mono hle (hobs bs u hm)⟩

#print axioms transition_fit
#print axioms drained_fit
#print axioms run_fit
#print axioms run_fit_of_fits

end DhcpEngineSpec.ServerExpiries
