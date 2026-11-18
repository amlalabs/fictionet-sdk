import DhcpClientWitness
import DhcpClientLeaseFits

/-! # A lease the client made, saved and booted with (witness run 11)

Run 1 (`lease_bound`) takes the translated client `engine enc
exampleClient` from its start to BOUND by the ten actions `boundActs`:
its Rust lease slot holds a lease `L` that stands for `x7.lease`. A host
saves that lease and reboots: a new client from the same start is
booted with it. Nothing here proves `LeaseFits` for the saved lease by
hand (run 6 does, `saved_fits`); the admission comes from run 1 itself:

* `bound_fits`, `bound_realistic`: run 1's actions all fit (two received
  messages decoded from concrete payloads) and the run is realistic;
* `reached_boot_taken` takes the host's call, the translated `Client.step`
  on `Boot (Some L)`, on the new client;
* the boot is consumed: INIT-REBOOT, the start timer runs at once, so the
  new client is REBOOTING with the DHCPREQUEST for run 1's address queued
  (`sv1`, RFC 2131 sections 3.2 and 4.3.2);
* the same call again on the REBOOTING client is refused with the client
  unchanged (the refusal side of `reached_boot_rust`): the spec's `boot`
  needs a stopped client (`reboot_none`);
* as an `Interface.Client`, the same boot, admitted and taken through
  `reached_boot_admitted` on run 1, is consumed to a `Reachable` client
  with the same view;
* outside the domain (`outside_boot`): the new client with its entropy
  index one past the machine limit is related to its view, and the boot
  is refused with the client unchanged (`reached_boot_outside`). -/

set_option maxRecDepth 8192

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

namespace Witness

open DhcpEngineSpec (ClientState ClientAction ClientObservation ClientTransition ClientPump
  ClientTimer ClientOperation)
open DhcpEngineSpec.Satisfiable (exampleClient exampleEntropy)

/-- Run 1's actions fit: the two received messages are read from the
concrete payloads `offerPayload` and `ackPayload`; the other actions
carry no data. -/
theorem bound_fits : ∀ x ∈ boundActs, x.Fits exampleClient := by
  obtain ⟨hoc, how⟩ := offer_conforms
  obtain ⟨hac, haw⟩ := ack_conforms
  intro x hx
  simp only [boundActs, offerActs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact trivial
  · exact trivial
  · exact trivial
  · exact ⟨offerPayload, offerWire, DhcpEngineSpec.Interface.Deliverable.of_conforms hoc, how⟩
  · exact trivial
  · exact ⟨_, ackWire, DhcpEngineSpec.Interface.Deliverable.of_conforms hac, haw⟩
  · exact trivial
  · exact trivial
  · exact trivial
  · exact trivial

/-- Run 1 is realistic: ten actions, 1000 ms on the clock. -/
theorem bound_realistic : DhcpEngineSpec.Interface.ClientRealistic boundActs := by
  exact ⟨by decide, by decide⟩

/-! ## The boot of the new client -/

/-- After the boot with the saved lease: INIT-REBOOT, the start timer due. -/
def sv0 : ClientState := DhcpEngineSpec.bootClient exampleEntropy {} (some x7.lease)

/-- After the start timer: REBOOTING, the DHCPREQUEST queued. -/
def sv1 : ClientState := DhcpEngineSpec.startClient exampleClient exampleEntropy sv0

theorem se0_quiet : DhcpEngineSpec.timerKind exampleClient {} = none := by decide
theorem sv0_due : DhcpEngineSpec.timerKind exampleClient sv0 = some .start := by decide
theorem sv0_room : DhcpEngineSpec.ClientOutputRoom exampleClient sv0 := by decide
theorem sv1_quiet : DhcpEngineSpec.timerKind exampleClient sv1 = none := by decide
theorem sv1_phase : sv1.phase = .rebooting := by decide
theorem sv1_request : ∃ d, sv1.outputs = [.send d] ∧ d.message.msgType = .request ∧
    d.message.requestedIp = some offered :=
  ⟨_, rfl, by decide, by decide⟩

theorem saved_boot_enabled : ClientTransition exampleClient exampleEntropy {}
    (.command (.boot (some x7.lease))) .consumed sv1 :=
  .step (.boot (.done _ se0_quiet) rfl start_room)
    (.step (.start _ sv0_due sv0_room) (.done _ sv1_quiet))

theorem saved_boot_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy {} (.command (.boot (some x7.lease))) o t) :
    o = .consumed ∧ t = sv1 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | boot hp0 _ _ =>
    rw [pump_quiet se0_quiet hp0] at hp
    refine ⟨rfl, ?_⟩
    cases hp with
    | done _ hk =>
      rw [show DhcpEngineSpec.bootClient exampleEntropy {} (some x7.lease) = sv0 from rfl,
        sv0_due] at hk
      cases hk
    | full _ hnr => exact absurd sv0_room hnr
    | step ht hp' =>
      rw [(DhcpEngineSpec.Satisfiable.timer_start sv0_due sv0_room).1 ht] at hp'
      exact pump_quiet sv1_quiet hp'
  | busy hp0 hnr =>
    rw [pump_quiet se0_quiet hp0] at hnr
    exact absurd start_room hnr


theorem sv1_room : DhcpEngineSpec.ClientOutputRoom exampleClient sv1 := by decide

/-- A second boot of the REBOOTING client has no spec transition: `boot`
needs a stopped client, and with room for an output it is not busy. -/
theorem reboot_none (o : ClientObservation) (t : ClientState) :
    ¬ ClientTransition exampleClient exampleEntropy sv1 (.command (.boot (some x7.lease))) o t := by
  rintro ⟨op, -⟩
  cases op with
  | boot hp0 hst _ =>
    rw [pump_quiet sv1_quiet hp0, sv1_phase] at hst
    cases hst
  | busy hp0 hnr =>
    rw [pump_quiet sv1_quiet hp0] at hnr
    exact absurd sv1_room hnr

/-- Witness run 11: run 1 reaches BOUND by `boundActs`, its Rust lease
slot holding `L`, which stands for `x7.lease`. A host saves `L`. A new
client from the start is booted with it: the translated `Client.step`
on `Boot (Some L)` (`reached_boot_taken`) is consumed, the new client
REBOOTING with the DHCPREQUEST for run 1's address queued and reached by
the one-action run. The same call again on the REBOOTING client is the
refusal side of `reached_boot_rust`: refused, the client unchanged, and
the spec has no transition. As an `Interface.Client`, the same boot is
admitted and taken through `reached_boot_admitted` (the admission from
run 1 itself), consumed to a reachable client with the same view. -/
theorem saved_reboot (enc : Dhcp.Interface.Encoder) :
    ∃ (s10 : Client (Slice U8) (usizeOf exampleClient.offerCapacity)
        (usizeOf exampleClient.outputCapacity)), ∃ os L s0 s1 s1r,
      Reached Examples.readSlice exampleClient exampleEntropy s10 w10 boundActs os ∧
      s10.lease = some L ∧ leaseOf Examples.readSlice s10 L = x7.lease ∧
      (impl enc).start = some s0 ∧
      fictionet_engine_dhcp.Client.step Examples.sliceRef Examples.sliceClone
        (specEntropy exampleEntropy) s0 () (.Command (.Boot (some L))) = ok (.Consumed, s1) ∧
      Reached Examples.readSlice exampleClient exampleEntropy s1 sv1
        [.command (.boot (some x7.lease))] [.consumed] ∧
      sv1.phase = .rebooting ∧
      (∃ d, sv1.outputs = [.send d] ∧ d.message.msgType = .request ∧
        d.message.requestedIp = some offered) ∧
      fictionet_engine_dhcp.Client.step Examples.sliceRef Examples.sliceClone
        (specEntropy exampleEntropy) s1 () (.Command (.Boot (some L))) = ok (.Refused, s1) ∧
      (∀ o t, ¬ ClientTransition exampleClient exampleEntropy sv1
        (.command (.boot (some x7.lease))) o t) ∧
      (ClientAction.command (.boot (some x7.lease))).Fits exampleClient ∧
      (impl enc).step exampleEntropy (some s0)
        (.command (.boot (some (leaseOf Examples.readSlice s10 L)))) = (some .consumed, some s1r) ∧
      (impl enc).Reachable exampleClient exampleEntropy (some s1r) ∧
      (impl enc).view (some s1r) = sv1 ∧
      Reached Examples.readSlice exampleClient exampleEntropy s1r sv1
        [.command (.boot (some x7.lease))] [.consumed] := by
  obtain ⟨-, -, -, -, -, -, st10, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hv10, -, -, -, s10, os10, rfl, hr10⟩ := lease_bound enc
  -- The Rust lease run 1 holds.
  have hlv := lease_view hr10.related
  rw [w10_lease] at hlv
  obtain ⟨L, hL, hLx⟩ : ∃ L, s10.lease = some L ∧ leaseOf Examples.readSlice s10 L = x7.lease := by
    cases h : s10.lease with
    | none => rw [h] at hlv; cases hlv
    | some L =>
      rw [h, Option.map_some] at hlv
      exact ⟨L, rfl, (Option.some.inj hlv).symm⟩
  -- The new client.
  have hs := (Examples.example_supported enc).2
  have h0 := DhcpEngineSpec.Interface.Client.Reachable.start (impl := impl enc)
    (c := exampleClient) (r := exampleEntropy)
  obtain ⟨s0, hst0, hr0⟩ := start_reached enc hs
  replace hr0 := hr0 exampleEntropy
  replace hst0 : (impl enc).start = some s0 := hst0
  rw [hst0] at h0
  have hw : SpecWithin {} (.command (.boot (some x7.lease))) := within_of (by decide)
  -- The host's call: `Client.step` on `Boot (Some L)`.
  have hcw : ClientWithin ({} : ClientState)
      (fictionet_engine_dhcp.Action.Command (.Boot (some L)) : Action (Slice U8)) := by
    simp only [ClientWithin]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨o, s1, hcall, ob, hob, ht, hr1⟩ := reached_boot_taken hr10 L hr0 hcw
    (by rw [hLx]; exact ⟨_, _, saved_boot_enabled⟩)
  rw [hLx] at ht hr1
  obtain ⟨rfl, hv1⟩ := saved_boot_only ht.spec
  have ho : o = .Consumed := by
    cases o <;> first | rfl | simp [obs] at hob
  subst ho
  rw [hv1] at hr1
  -- The same call again, on the REBOOTING client: the refusal side.
  have hcw1 : ClientWithin sv1
      (fictionet_engine_dhcp.Action.Command (.Boot (some L)) : Action (Slice U8)) := by
    simp only [ClientWithin]
    decide
  have hcall2 : fictionet_engine_dhcp.Client.step Examples.sliceRef Examples.sliceClone
      (specEntropy exampleEntropy) s1 () (.Command (.Boot (some L))) = ok (.Refused, s1) := by
    obtain ⟨o2, s2, hs2, h2 | ⟨rfl, rfl, -⟩⟩ := reached_boot_rust hr10 L hr1 hcw1
    · obtain ⟨_, -, ht2, -⟩ := h2
      rw [hLx] at ht2
      exact absurd ht2.spec (reboot_none _ _)
    · exact hs2
  -- The same boot through the Interface, admitted by run 1.
  obtain ⟨hfit, obr, s1r, her, htr, hr1r⟩ := reached_boot_admitted hr10 bound_fits
    bound_realistic (Or.inl hL) hr0 (by rw [hLx]; exact hw)
    (by rw [hLx]; exact ⟨_, _, saved_boot_enabled⟩)
  rw [hLx] at hfit her htr hr1r
  obtain ⟨rfl, hv1r⟩ := saved_boot_only htr.spec
  have hstep : (impl enc).step exampleEntropy (some s0) (.command (.boot (some x7.lease))) =
      (some .consumed, some s1r) := her
  have hv0 : (impl enc).view (some s0) = {} := viewOf_related hr0.related
  have hreach := DhcpEngineSpec.Interface.Client.Reachable.step h0
    (a := .command (.boot (some x7.lease))) (hv0 ▸ ⟨hw, hfit⟩) (hv0 ▸ ⟨_, _, saved_boot_enabled⟩)
  rw [hstep] at hreach
  rw [hv1r] at hr1r
  refine ⟨s10, os10, L, s0, s1, s1r, hr10, hL, hLx, hst0, hcall, hr1, sv1_phase, sv1_request,
    hcall2, reboot_none, hfit, hLx ▸ hstep, hreach, hv1r, hr1r⟩

/-- Witness of `reached_boot_outside`: run 11's new client with its
entropy index set one past the machine limit (`LIMIT + 1`) is a client
struct related to its view, that view is outside the domain (its entropy
index is past the limit), and the host's boot with any saved Rust lease
is refused with the client unchanged. -/
theorem outside_boot (enc : Dhcp.Interface.Encoder) :
    ∃ (s0 : Client (Slice U8) (usizeOf exampleClient.offerCapacity)
        (usizeOf exampleClient.outputCapacity)),
      (impl enc).start = some s0 ∧
      ∃ a, Related Examples.readSlice exampleClient
          { s0 with entropy_index := 4611686018427387905#u64 } a ∧
        limit < a.entropyIndex ∧
        ∀ L : Lease (Slice U8),
          fictionet_engine_dhcp.Client.step Examples.sliceRef Examples.sliceClone
              (specEntropy exampleEntropy) { s0 with entropy_index := 4611686018427387905#u64 } ()
              (.Command (.Boot (some L))) =
            ok (.Refused, { s0 with entropy_index := 4611686018427387905#u64 }) := by
  have hs := (Examples.example_supported enc).2
  obtain ⟨s0, hst0, hr0⟩ := start_reached enc hs
  replace hr0 := hr0 exampleEntropy
  obtain ⟨xs, hq, -⟩ := hr0.related.queue
  have hrel : Related Examples.readSlice exampleClient
      { s0 with entropy_index := 4611686018427387905#u64 }
      (view Examples.readSlice { s0 with entropy_index := 4611686018427387905#u64 } xs) :=
    ⟨hr0.related.fixed, hr0.related.rows, xs, hq, rfl⟩
  have hlim : limit < (view Examples.readSlice
      { s0 with entropy_index := 4611686018427387905#u64 } xs).entropyIndex := by
    simp only [view, limit]
    decide
  refine ⟨s0, hst0, _, hrel, hlim, fun L => reached_boot_outside hrel L (not_within_of ?_)⟩
  exact Or.inr (Or.inl hlim)

end Witness

end DhcpClient

#print axioms DhcpClient.Witness.bound_fits
#print axioms DhcpClient.Witness.bound_realistic
#print axioms DhcpClient.Witness.reboot_none
#print axioms DhcpClient.Witness.saved_reboot
#print axioms DhcpClient.Witness.outside_boot
