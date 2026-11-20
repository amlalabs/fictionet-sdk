import DhcpClientAddresses
import DhcpClientCandidate
import DhcpEngineSpec.ClientOutputBound

/-! # The client invariant

`Inv msg c s a` holds of a translated client `s` and the spec state `a`
it stands for (`Related`) between calls and between the steps inside a
call:

* every counter of `a` is within its machine-integer bound (`Within`);
* the current transaction started no later than now (so `started_at`
  plus a minute fits in 64 bits), and its request was sent no later than
  now (so the lease times `times` counts from `request_at` fit too);
* the outputs and the reserved deadline slots fit the queue
  (`ClientOutputBound.charge`, RFC 2131 section 4.4.5);
* the Rust's own fields of each collected offer and of the chosen one
  agree with its message (`OfferFacts`, `ChosenFact`);
* `release_ahead` is the position of the newest queued DHCPRELEASE for the
  releasing lease (`ReleaseAhead`, RFC 2131 section 4.4.6);
* a candidate lease exists only while requesting or rebooting
  (`CandidatePhase`, spec only, `DhcpClientCandidate`).

The counters grow inside a call: a timer step draws at most twice and
adds at most one try. `Budget n a` says `n` more timer steps fit under
the machine bound. A public call starts within `LIMIT` (the Rust checks
`within`), which is `Budget 3`, enough for the three rounds of the pump.

`Inv.timer`: a timer step from a state with `Inv` and `Budget (n + 1)`,
to a state the Rust reached keeping its bookkeeping (`Frame`), has `Inv`
and `Budget n`. Its spec half is `timer_effects`: a timer step keeps the
clock and the releasing lease, moves the start of the transaction only to
now, draws at most twice, adds at most one try, and only appends outputs,
none of them a DHCPRELEASE. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

open DhcpEngineSpec in
/-- An output that is a DHCPRELEASE. -/
def isRelease : ClientOutput → Bool
  | .send x => x.message.msgType == .release
  | _ => false

theorem releaseFor_isRelease (x : Dhcp.IPv4) (o : DhcpEngineSpec.ClientOutput)
    (h : releaseFor x o = true) : isRelease o = true := by
  cases o <;> simp_all [releaseFor, isRelease]

/-- Appending outputs none of which is a DHCPRELEASE keeps `ReleaseAhead`. -/
theorem ReleaseAhead.append_plain {k : Nat} {r : Option DhcpEngineSpec.Lease}
    {os ys : List DhcpEngineSpec.ClientOutput} (h : ReleaseAhead k r os)
    (hys : ys.all (fun y => !isRelease y) = true) : ReleaseAhead k r (os ++ ys) :=
  h.append fun l _ => by
    rw [List.any_eq_false]
    intro y hy hr
    have := List.all_eq_true.mp hys y hy
    simp [releaseFor_isRelease _ _ hr] at this

/-! ## What a timer step does to the counters and the outputs -/

section Spec

open DhcpEngineSpec

/-- What a timer step keeps, and how far it moves the counters. -/
structure TimerEffects (a a' : ClientState) : Prop where
  now : a'.now = a.now
  releasing : a'.releasing = a.releasing
  started : a'.startedAt = a.startedAt ∨ a'.startedAt = a.now
  requestAt : a'.requestAt = a.requestAt ∨ a'.requestAt = a.now
  entropy : a'.entropyIndex ≤ a.entropyIndex + 2
  tries : a'.tries ≤ a.tries + 1
  outputs : ∃ ys, a'.outputs = a.outputs ++ ys ∧ ys.all (fun y => !isRelease y) = true

/-- The closing tactic for one field of `TimerEffects`, once the step's
spec functions are unfolded and their cases split. -/
local macro "effects_close" : tactic => `(tactic| (
  all_goals try (first | exact Or.inl rfl | exact Or.inr rfl)
  all_goals try (simp only [restartClient, newTransaction, emitClient, scheduleRetry,
    scheduleRenewal]; split <;> simp; done)
  all_goals try (simp [restartClient, newTransaction, emitClient, scheduleRetry,
    scheduleRenewal]; done)
  all_goals try (simp [restartClient, newTransaction, emitClient, scheduleRetry,
    scheduleRenewal]; omega)
  all_goals try (refine ⟨[], ?_, rfl⟩; simp [restartClient, scheduleRetry, scheduleRenewal]; done)
  all_goals try (refine ⟨_, rfl, ?_⟩; simp [isRelease, clientMessage]; done)))

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- What `retryClient` does to the fields of `TimerEffects`. -/
theorem retry_effects (c : DhcpEngineSpec.ClientConfig) (r : Entropy) (s : ClientState) :
    TimerEffects s (retryClient c r s) := by
  unfold retryClient
  cases hp : c.retransmissionIdentifiers <;> simp only [hp]
  all_goals
    split
    all_goals refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    effects_close

set_option maxHeartbeats 4000000 in
theorem timer_effects {c : DhcpEngineSpec.ClientConfig} {r : Entropy} {a a' : ClientState}
    (h : ClientTimer c r a a') : TimerEffects a a' := by
  cases h
  case retry => exact retry_effects c r _
  case rejectOffers =>
    have e := retry_effects c r { a with offers := [], chooseAt := none }
    exact ⟨e.now, e.releasing, e.started, e.requestAt, e.entropy, e.tries, e.outputs⟩
  all_goals
    try simp only [expireClient, beginRenewal, chooseOffer, startClient, giveUpClient]
    try split
    all_goals try split
    all_goals try split
    all_goals refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    effects_close

end Spec

/-! ## The invariant -/

section Client

variable {B : Type} {OFFERS OUT : Usize}

/-- `n` more timer steps fit under the machine bound: the clock within
`LIMIT`, and room for two draws and one try per step. -/
def Budget (n : Nat) (a : DhcpEngineSpec.ClientState) : Prop :=
  a.now ≤ limit ∧ a.entropyIndex + 2 * n ≤ 2 * limit ∧ a.tries + n ≤ 2 * limit

theorem Budget.within {n : Nat} {a : DhcpEngineSpec.ClientState} (h : Budget n a) : Within a :=
  ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩

theorem Budget.mono {n m : Nat} {a : DhcpEngineSpec.ClientState} (h : Budget n a) (hm : m ≤ n) :
    Budget m a :=
  ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩

/-- Counters within `LIMIT`, as the Rust's `within` checks at the start
of a call, leave room for the three rounds of the pump. -/
theorem budget_of_limit {a : DhcpEngineSpec.ClientState} (hn : a.now ≤ limit)
    (hi : a.entropyIndex ≤ limit) (ht : a.tries ≤ limit) : Budget 3 a :=
  ⟨hn, by unfold limit at *; omega, by unfold limit at *; omega⟩

/-- The client invariant (see the module comment). -/
structure Inv (msg : Received B → DhcpEngineSpec.Message) (c : DhcpEngineSpec.ClientConfig)
    (s : Client B OFFERS OUT) (a : DhcpEngineSpec.ClientState) : Prop where
  within : Within a
  started : a.startedAt ≤ a.now
  requested : a.requestAt ≤ a.now
  charge : DhcpEngineSpec.ClientOutputBound.charge a ≤ c.outputCapacity
  facts : OfferFacts msg c s
  chosen : ChosenFact msg c s
  ahead : ReleaseAhead s.release_ahead.val a.releasing a.outputs
  candidate : CandidatePhase a

variable {msg : Received B → DhcpEngineSpec.Message} {c : DhcpEngineSpec.ClientConfig}

/-- The translated start of a call's `started_at` bound. -/
theorem Inv.started_at {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) : s.started_at.val ≤ limit := by
  obtain ⟨xs, -, rfl⟩ := h.queue
  have := hi.started
  have := hi.within.1
  simp only [view] at *
  omega

/-- The translated start of a call's `request_at` bound. -/
theorem Inv.request_at {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hi : Inv msg c s a) : s.request_at.val ≤ limit := by
  obtain ⟨xs, -, rfl⟩ := h.queue
  have := hi.requested
  have := hi.within.1
  simp only [view] at *
  omega

/-- A new client has the invariant: `release_ahead` is 0 with an empty
queue, and there is no collected or chosen offer. -/
theorem Inv.blank {s : Client B OFFERS OUT} (h : Blank s) : Inv msg c s {} where
  within := by simp [Within, limit]
  started := le_refl _
  requested := le_refl _
  charge := by
    simp [DhcpEngineSpec.ClientOutputBound.charge, DhcpEngineSpec.ClientOutputBound.reserved]
  facts := fun i hi o ho => by rw [h.2.2 i hi] at ho; cases ho
  chosen := fun o ho => by rw [h.2.1] at ho; cases ho
  ahead := by rw [h.1]; exact ReleaseAhead.empty _
  candidate := candidatePhase_start

/-- `new_configured` with the invariant: on a configuration that is `c`,
a client `new` makes stands for the start state `{}` and has `Inv`. -/
theorem new_inv_configured (OFFERS OUT : Usize) (inst : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (cfg : ClientConfig) (hc : Configures OFFERS OUT cfg c) :
    ∃ r, Client.new OFFERS OUT inst cl cfg = ok r ∧
      match r with
      | some s => Related msg c s {} ∧ Inv msg c s {} ∧ Supported c
      | none => ¬ Supported c := by
  obtain ⟨r, hr, hm⟩ := new_configured OFFERS OUT inst cl msg cfg c hc
  refine ⟨r, hr, ?_⟩
  cases r with
  | none => exact hm
  | some s => exact ⟨hm.1, Inv.blank hm.2.1, hm.2.2⟩

/-- `Machines.Starts` with the invariant, over every Rust configuration:
a client `new` makes stands for the start state `{}` of a `Supported`
spec configuration that `cfg` is, and has `Inv`; `new` refuses exactly
the configurations that are no `Supported` spec configuration. -/
theorem new_inv (OFFERS OUT : Usize) (inst : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (cfg : ClientConfig) :
    ∃ r, Client.new OFFERS OUT inst cl cfg = ok r ∧
      match r with
      | some s => ∃ c, Configures OFFERS OUT cfg c ∧ Related msg c s {} ∧ Inv msg c s {} ∧
          Supported c
      | none => ∀ c, Configures OFFERS OUT cfg c → ¬ Supported c := by
  obtain ⟨r, hr, hm⟩ := new_starts OFFERS OUT inst cl msg cfg
  refine ⟨r, hr, ?_⟩
  cases r with
  | none => exact hm
  | some s =>
    obtain ⟨c, hc, h, hb, hs⟩ := hm
    exact ⟨c, hc, h, Inv.blank hb, hs⟩

/-- A timer step keeps the invariant and uses one step of the budget. -/
theorem Inv.timer {r : DhcpEngineSpec.Entropy} {n : Nat} {s s' : Client B OFFERS OUT}
    {a a' : DhcpEngineSpec.ClientState} (hi : Inv msg c s a) (hb : Budget (n + 1) a)
    (ht : DhcpEngineSpec.ClientTimer c r a a') (hf : Frame msg c s s') :
    Inv msg c s' a' ∧ Budget n a' := by
  have e := timer_effects ht
  have hb' : Budget n a' := by
    obtain ⟨h1, h2, h3⟩ := hb
    refine ⟨e.now ▸ h1, ?_, ?_⟩
    · have := e.entropy; omega
    · have := e.tries; omega
  refine ⟨⟨hb'.within, ?_, ?_, DhcpEngineSpec.ClientOutputBound.timer_charge ht hi.charge,
    hf.facts hi.facts, hf.chosen hi.chosen, ?_, candidatePhase_timer hi.candidate ht⟩, hb'⟩
  · rcases e.started with h | h <;> rw [h, e.now]
    exact hi.started
  · rcases e.requestAt with h | h <;> rw [h, e.now]
    exact hi.requested
  · obtain ⟨ys, hys, hplain⟩ := e.outputs
    rw [hf.ahead, e.releasing, hys]
    exact hi.ahead.append_plain hplain

end Client

end DhcpClient

#print axioms DhcpClient.timer_effects
#print axioms DhcpClient.Inv.timer
#print axioms DhcpClient.new_inv
