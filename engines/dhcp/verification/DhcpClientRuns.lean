import DhcpClientBoot
import DhcpClientWake
import DhcpClientExamples

/-! # Concrete runs through the step theorems

A run of the translated client, each call taken through its step
theorem, so every hypothesis those theorems carry is met and the branch
each call takes is the one the spec requires. The runs through the
Interface, from a new client to BOUND and on to a release, are in
`DhcpClientWitness`.

The buffer type is a byte slice whose `as_ref` and `clone` return their
argument, so `AsBytes` and `Faithful` hold, and a received message
stands for `msgOf id`, the protocol's reading of its payload.

* `boot_discover`: a new client, `command Boot(None)`, `tick 1000`,
  `drain`. The boot is `ClientOperation.boot`; at 1000 ms the start timer
  is due, so the tick's pump takes `ClientPump.step` through
  `ClientTimer.start` (and so `fire_spec`'s taken branch); the drain
  returns the DHCPDISCOVER. `wake` is 1000 after the boot. -/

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

end Examples

end DhcpClient

#print axioms DhcpClient.Examples.boot_discover
