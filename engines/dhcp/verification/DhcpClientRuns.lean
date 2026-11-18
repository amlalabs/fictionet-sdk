import DhcpClientBoot
import DhcpClientWake
import DhcpClientExamples

/-! # Concrete runs through the step theorems

Two runs of the translated client, each call taken through its step
theorem, so every hypothesis those theorems carry is met and the branch
each call takes is the one the spec requires.

The buffer type is a byte slice whose `as_ref` and `clone` return their
argument, so `AsBytes` and `Faithful` hold, and a received message
stands for `msgOf id`, the protocol's reading of its payload.

* `boot_discover`: a new client, `command Boot(None)`, `tick 1000`,
  `drain`. The boot is `ClientOperation.boot`; at 1000 ms the start timer
  is due, so the tick's pump takes `ClientPump.step` through
  `ClientTimer.start` (and so `fire_spec`'s taken branch); the drain
  returns the DHCPDISCOVER. `wake` is 1000 after the boot.
* `release_run`: a client holding a lease, with `Related`, `Inv` and
  `Settled` shown, then `command Release` (Consumed: the spec's release,
  with `release_ahead` 1 pointing at the queued DHCPRELEASE and the
  released address still in `addresses`), then `drain`, which takes the
  DHCPRELEASE and lowers `release_ahead` to 0. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

namespace Examples

/-- A byte slice reads as itself. -/
def sliceRef : core.convert.AsRef (Slice U8) (Slice U8) := ⟨fun p => ok p⟩

/-- A byte slice clones to itself. -/
def sliceClone : core.clone.Clone (Slice U8) := BuiltinClone (Slice U8)

/-- The spec message a received byte slice stands for. -/
abbrev readSlice : Received (Slice U8) → DhcpEngineSpec.Message := msgOf id

theorem slice_bytes : AsBytes sliceRef id := fun _ => rfl

theorem slice_faithful : Faithful sliceClone readSlice := fun m => ⟨m.payload, rfl, rfl⟩

theorem out_fits : (16#usize).val + 6 ≤ Usize.max := by scalar_tac

theorem room_start : DhcpEngineSpec.ClientOutputRoom spec {} := by
  simp [DhcpEngineSpec.ClientOutputRoom, spec]

/-- The state after the boot. -/
def booted : DhcpEngineSpec.ClientState := DhcpEngineSpec.bootClient source {} none

theorem booted_kind : DhcpEngineSpec.timerKind spec booted = none := by decide

theorem booted_due : DhcpEngineSpec.timerKind spec { booted with now := 0 + 1000 } = some .start := by
  decide

/-- The state after the start timer at 1000 ms. -/
def started : DhcpEngineSpec.ClientState :=
  DhcpEngineSpec.startClient spec source { booted with now := 0 + 1000 }

theorem started_kind : DhcpEngineSpec.timerKind spec started = none := by decide

theorem started_outputs : ∃ d, started.outputs = [.send d] ∧ d.message.msgType = .discover := by
  refine ⟨_, rfl, ?_⟩
  decide

/-- A new client booted with no saved lease, then 1000 ms later: the
start timer sends a DHCPDISCOVER, which the drain returns. -/
theorem boot_discover :
    ∃ s0 s1 s2 s3 x, Client.new 4#usize 16#usize sliceRef sliceClone config = ok (some s0) ∧
      Client.command sliceRef sliceClone entropy s0 () (Command.Boot none) = ok (.Consumed, s1) ∧
      Client.wake sliceRef sliceClone s1 = ok (some 1000#u64) ∧
      Client.tick sliceRef sliceClone entropy s1 () 1000#u64 = ok (true, s2) ∧
      Client.drain sliceRef sliceClone entropy s2 () = ok (some x, s3) ∧
      DhcpEngineSpec.ClientTimer spec source { booted with now := 0 + 1000 } started ∧
      Related readSlice spec s2 started ∧
      (∃ d, output readSlice s2.config s2.fallback s2.prl_filtered x = .send d ∧
        d.message.msgType = .discover) := by
  obtain ⟨r0, hr0, hm0⟩ := new_inv_configured (msg := readSlice) (c := spec) 4#usize 16#usize sliceRef
    sliceClone config
    corresponds
  cases r0 with
  | none => exact absurd spec_supported hm0
  | some s0 =>
  obtain ⟨h0, hi0, -⟩ := hm0
  -- The boot.
  obtain ⟨ans, s1, hc1, hres1⟩ := command_boot_spec (inst := sliceRef) entropy_rel slice_faithful
    out_fits h0 hi0 (settled_start spec) none
  have hop : DhcpEngineSpec.ClientOperation spec source {} (.command (.boot none)) .consumed
      booted := .boot ((settled_start spec).pump source) rfl room_start
  rcases hres1 with ⟨rfl, a1, ht1, h1, hi1, -⟩ | ⟨rfl, -, ht⟩ | ⟨rfl, -, hno | hno⟩
  rotate_left
  · cases ht with
    | step op _ => cases op with
      | busy _ hnr => exact absurd room_start ((settled_start spec).pump_eq ‹_› ▸ hnr)
  · simp [limit] at hno
  · exact absurd hop (hno _ _)
  have ha1 : a1 = booted := by
    cases ht1 with
    | step op hp =>
      cases op with
      | boot hp0 _ _ =>
        rw [(settled_start spec).pump_eq hp0] at hp
        exact (Settled.pump_eq (Or.inl booted_kind) hp)
  subst ha1
  -- The wake moment.
  have hst1 : s1.started_at.val ≤ limit := Inv.started_at h1 hi1
  obtain ⟨w, hw, hwv⟩ := wake_spec (inst := sliceRef) (cl := sliceClone) h1 hst1
  have hw' : w = some 1000#u64 := by
    have : wakeOf booted = some 1000 := by decide
    rw [this] at hwv
    cases w with
    | none => cases hwv
    | some v => simp only [Option.map_some, Option.some.injEq] at hwv; congr; scalar_tac
  -- The tick.
  obtain ⟨b, s2, hc2, hres2⟩ := tick_spec (inst := sliceRef) entropy_rel slice_faithful out_fits
    h1 hi1 1000#u64
  rcases hres2 with ⟨rfl, a2, hadv, -, h2, hi2, -⟩ | ⟨-, -, hno⟩
  swap
  · exfalso; revert hno; decide
  have ha2 : a2 = started := by
    cases hadv with
    | current hp =>
      have hnow : ({ booted with now := booted.now + (1000#u64).val } :
          DhcpEngineSpec.ClientState) = { booted with now := 0 + 1000 } := rfl
      rw [hnow] at hp
      cases hp with
      | done _ hk => rw [booted_due] at hk; cases hk
      | full _ hnr => exact absurd (by decide) hnr
      | step ht hp' =>
        cases ht <;> first
          | (exact Settled.pump_eq (Or.inl started_kind) hp')
          | (rename_i hk; rw [booted_due] at hk; cases hk)
          | (rename_i hk _; rw [booted_due] at hk; cases hk)
          | (rename_i hk _ _; rw [booted_due] at hk; cases hk)
          | (rename_i hk _ _ _ _; rw [booted_due] at hk; cases hk)
  subst ha2
  -- The drain.
  obtain ⟨o, s3, hc3, hres3⟩ := drain_spec (inst := sliceRef) entropy_rel slice_faithful out_fits
    h2 hi2 (Or.inl started_kind)
  obtain ⟨d, hd, hdk⟩ := started_outputs
  rcases hres3 with ⟨-, hnil, -⟩ | ⟨x, rfl, hhead, -⟩ | ⟨-, -, hno⟩
  · rw [hd] at hnil; cases hnil
  · refine ⟨s0, s1, s2, s3, x, hr0, hc1, hw ▸ hw' ▸ rfl, hc2, hc3,
      .start _ booted_due (by decide), h2, d, ?_, hdk⟩
    rw [hd] at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    exact hhead.symm
  · exfalso; revert hno; decide

/-! ## Releasing a held lease -/

/-- A lease on 10.0.0.5 from 10.0.0.1, with no source message: T1 at
30 minutes, T2 at 52.5 minutes, expiry at an hour. -/
def heldLease : Lease (Slice U8) where
  configuration := {
    address := 167772165#u32
    source := none
    vendor := false
    covered := Codes.NONE
    broadcast := none }
  server := 167772161#u32
  origin := 0#u64
  t1 := some 1800000#u64
  t2 := some 3150000#u64
  expires := some 3600000#u64

/-- A client holding `heldLease`, BOUND. -/
def holding (s : Client (Slice U8) 4#usize 16#usize) : Client (Slice U8) 4#usize 16#usize :=
  { s with phase := Phase.Bound, lease := some heldLease }

/-- `k` is the position of the only DHCPRELEASE in a two-output queue. -/
theorem ahead_one {k : Nat} {l : DhcpEngineSpec.Lease} {x y : DhcpEngineSpec.ClientOutput}
    (h : ReleaseAhead k (some l) [x, y]) (hx : releaseFor l.configuration.address x = true)
    (hy : releaseFor l.configuration.address y = false) : k = 1 := by
  have hle := h.le
  simp only [List.length_cons, List.length_nil] at hle
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have := h.after l rfl 0 (by simp) (le_refl 0)
    simp [hx] at this
  · rfl
  · obtain ⟨l', hl', hr⟩ := h.newest (by omega)
    cases hl'
    simp [hy] at hr

/-- With one output that is not a DHCPRELEASE, nothing is counted. -/
theorem ahead_zero {k : Nat} {l : DhcpEngineSpec.Lease} {y : DhcpEngineSpec.ClientOutput}
    (h : ReleaseAhead k (some l) [y]) (hy : releaseFor l.configuration.address y = false) :
    k = 0 := by
  have hle := h.le
  simp only [List.length_cons, List.length_nil] at hle
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rfl
  · obtain ⟨l', hl', hr⟩ := h.newest (by omega)
    cases hl'
    simp [hy] at hr

/-- A client holding a lease, with `Related`, `Inv` and `Settled` shown,
releases it: `command Release` is consumed, `release_ahead` counts the
queued DHCPRELEASE, whose address stays in `addresses`; the drain returns
that DHCPRELEASE and the count drops to 0. -/
theorem release_run :
    ∃ s0 s1 s2 x ad, Client.new 4#usize 16#usize sliceRef sliceClone config = ok (some s0) ∧
      Related readSlice spec (holding s0) (view readSlice (holding s0) []) ∧
      Inv readSlice spec (holding s0) (view readSlice (holding s0) []) ∧
      Settled spec (view readSlice (holding s0) []) ∧
      Client.command sliceRef sliceClone entropy (holding s0) () Command.Release =
        ok (.Consumed, s1) ∧
      s1.release_ahead.val = 1 ∧
      Client.addresses sliceRef sliceClone s1 = ok ad ∧
      ad.releasing.map w32 = some (w32 167772165#u32) ∧
      Client.drain sliceRef sliceClone entropy s1 () = ok (some x, s2) ∧
      (∃ d, output readSlice s1.config s1.fallback s1.prl_filtered x = .send d ∧
        d.message.msgType = .release) ∧
      s2.release_ahead.val = 0 := by
  obtain ⟨r0, hr0, hm0⟩ := new_inv_configured (msg := readSlice) (c := spec) 4#usize 16#usize sliceRef
    sliceClone config
    corresponds
  cases r0 with
  | none => exact absurd spec_supported hm0
  | some s0 =>
  obtain ⟨h0, hi0, -⟩ := hm0
  obtain ⟨xs, hq, hv⟩ := h0.queue
  have hxs : xs = [] := by
    have := congrArg DhcpEngineSpec.ClientState.outputs hv
    simpa [view] using this.symm
  subst hxs
  let LL := lease readSlice (s0.fallback.val.map parameter) heldLease
  let AL : DhcpEngineSpec.ClientState := { phase := .bound, lease := some LL }
  have hvL : view readSlice (holding s0) [] = AL := by
    have e : view readSlice (holding s0) [] =
        { view readSlice s0 [] with phase := .bound, lease := some LL } := rfl
    rw [e, ← hv]
  have hL : Related readSlice spec (holding s0) AL := ⟨h0.fixed, h0.rows, [], hq, hvL.symm⟩
  have hiL : Inv readSlice spec (holding s0) AL := {
    within := by simp [Within, AL, limit]
    started := le_refl _
    requested := le_refl _
    charge := by
      simp [DhcpEngineSpec.ClientOutputBound.charge, DhcpEngineSpec.ClientOutputBound.reserved,
        AL, spec]
    facts := hi0.facts
    chosen := hi0.chosen
    ahead := hi0.ahead
    candidate := candidatePhase_none rfl }
  have hkind : DhcpEngineSpec.timerKind spec AL = none := by
    simp [DhcpEngineSpec.timerKind, DhcpEngineSpec.reached, AL, LL, lease, heldLease]
  have hsetL : Settled spec AL := Or.inl hkind
  have hroom : DhcpEngineSpec.ClientOutputRoom spec AL := by
    simp [DhcpEngineSpec.ClientOutputRoom, AL, spec]
  -- The release.
  obtain ⟨ans, s1, hc1, hres1⟩ := command_release_spec (inst := sliceRef) entropy_rel
    slice_faithful out_fits hL hiL hsetL
  have hop : DhcpEngineSpec.ClientOperation spec source AL (.command .release) .consumed
      (DhcpEngineSpec.releaseClient spec AL LL) := .release (hsetL.pump source) rfl hroom
  rcases hres1 with ⟨rfl, a1, ht1, h1, hi1, -⟩ | ⟨rfl, -, ht⟩ | ⟨rfl, -, hno | hno⟩
  rotate_left
  · cases ht with
    | step op _ => cases op with
      | busy hp hnr => exact absurd hroom (hsetL.pump_eq hp ▸ hnr)
  · simp [AL, limit] at hno
  · exact absurd hop (hno _ _)
  let R := DhcpEngineSpec.releaseClient spec AL LL
  have hkR : DhcpEngineSpec.timerKind spec R = none := by
    simp [R, DhcpEngineSpec.timerKind, DhcpEngineSpec.releaseClient, DhcpEngineSpec.emitClient,
      AL, DhcpEngineSpec.reached]
  have ha1 : a1 = R := by
    cases ht1 with
    | step op hp =>
      cases op with
      | release hp0 hl _ =>
        rw [hsetL.pump_eq hp0] at hl hp
        simp only [AL, Option.some.injEq] at hl
        subst hl
        exact Settled.pump_eq (Or.inl hkR) hp
  subst ha1
  have hrel : releaseFor LL.configuration.address
      (.send ⟨DhcpEngineSpec.clientMessage spec AL (.release LL),
        DhcpEngineSpec.clientDestination spec AL (.release LL)⟩) = true := by
    simp [releaseFor, DhcpEngineSpec.clientMessage]
  have hnot : ∀ a, releaseFor a (.notice (.stopAddress LL.configuration.address)) = false := by
    intro a; rfl
  have hRout : R.outputs = [.send ⟨DhcpEngineSpec.clientMessage spec AL (.release LL),
      DhcpEngineSpec.clientDestination spec AL (.release LL)⟩,
      .notice (.stopAddress LL.configuration.address)] := by
    simp [R, DhcpEngineSpec.releaseClient, DhcpEngineSpec.emitClient, AL]
  have hRrel : R.releasing = some LL := rfl
  have hk1 : s1.release_ahead.val = 1 := by
    have := hi1.ahead
    rw [hRout, hRrel] at this
    exact ahead_one this hrel (hnot _)
  -- The addresses.
  obtain ⟨ad, had, -, hadr⟩ := addresses_spec (inst := sliceRef) (cl := sliceClone) h1 hi1.ahead
  have hadr' : ad.releasing.map w32 = some (w32 167772165#u32) := by
    rw [hadr, hRrel]
    have hq : DhcpEngineSpec.releaseQueued R LL.configuration.address = true := by
      rw [releaseQueued_eq, hRout]; simp [hrel]
    simp only [LL, lease, heldLease, configuration] at hq ⊢
    have hnr : DhcpEngineSpec.reached R.now (some 3600000) = false := by
      simp [R, DhcpEngineSpec.releaseClient, DhcpEngineSpec.emitClient, AL,
        DhcpEngineSpec.reached]
    simp [hq, hnr]
  -- The drain.
  have hsetR : Settled spec R := Or.inl hkR
  obtain ⟨o, s2, hc2, hres2⟩ := drain_spec (inst := sliceRef) entropy_rel slice_faithful out_fits
    h1 hi1 hsetR
  rcases hres2 with ⟨-, hnil, -⟩ | ⟨x, rfl, hhead, a3, ht3, -, hi3, -⟩ | ⟨-, -, hno⟩
  · rw [hRout] at hnil; cases hnil
  · have ha3 : a3 = { R with outputs := [.notice (.stopAddress LL.configuration.address)] } := by
      cases ht3 with
      | step op hp =>
        cases op with
        | drain o rest h =>
          rw [hRout] at h
          simp only [List.cons.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact Settled.pump_eq (Or.inl (by simpa [DhcpEngineSpec.timerKind] using hkR)) hp
    subst ha3
    have hk0 : s2.release_ahead.val = 0 := by
      have := hi3.ahead
      simp only [hRrel] at this
      exact ahead_zero this (hnot _)
    rw [hRout] at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    exact ⟨s0, s1, s2, x, ad, hr0, hvL ▸ hL, hvL ▸ hiL, hvL ▸ hsetL, hc1, hk1, had, hadr', hc2,
      ⟨_, hhead.symm, by simp [DhcpEngineSpec.clientMessage]⟩, hk0⟩
  · simp [R, DhcpEngineSpec.releaseClient, DhcpEngineSpec.emitClient, AL, limit] at hno

end Examples

end DhcpClient

#print axioms DhcpClient.Examples.boot_discover
