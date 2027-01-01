import StackProofs.Top.Accept.RunSteps

/-! # What the recording device shows is what the device showed

A run on the recording device leaves the entries of the device under it, and the frames read, the frames written and
the lengths refused are the same. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {D : Type} {driver : device.Device D}

private theorem recorded_transmit {dev : D × List (PublicDeviceEntry D)} {now : fictionet_core.Time} {len : Usize} {raw back}
    (ran : (recordingDevice driver).transmit dev now len = ok (raw, back)) :
    ∃ plain, driver.transmit dev.1 now len = ok (raw, plain) ∧
      ∀ given, back given = (plain given, dev.2 ++ [.asked now dev.1 len raw given (plain given)]) := by
  obtain ⟨⟨_, plain⟩, run, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact ⟨plain, run, fun _ => rfl⟩

theorem recorded_order {before after : D × List (PublicDeviceEntry D)} {marks calls}
    (order : PublicDeviceOrder (recordingDevice driver) before marks calls after) :
    ∃ entries plain, after.2 = before.2 ++ entries ∧ PublicDeviceOrder driver before.1 entries plain after.1 ∧
      readIn plain = readIn calls ∧ wroteIn plain = wroteIn calls ∧ refusedIn plain = refusedIn calls := by
  induction order with
  | done => exact ⟨[], [], (List.append_nil _).symm, .done _, rfl, rfl, rfl⟩
  | nothing receive _ ih =>
    obtain ⟨entries, plain, left, order, reads, writes, refused⟩ := ih
    obtain ⟨⟨_, _⟩, run, receive⟩ := Library.bind_ok_inv receive
    cases Library.ok_inj receive
    exact ⟨_, _, by rw [left, List.append_assoc]; rfl, .nothing run order, reads, writes, refused⟩
  | @received _ _ _ _ _ limit _ _ _ receive release _ ih =>
    obtain ⟨entries, plain, left, order, reads, writes, refused⟩ := ih
    obtain ⟨⟨_, _⟩, run, receive⟩ := Library.bind_ok_inv receive
    cases Library.ok_inj receive
    obtain ⟨_, back, release⟩ := Library.bind_ok_inv release
    cases Library.ok_inj release
    exact ⟨_, _, by rw [left, List.append_assoc, List.append_assoc]; rfl, .received (limit := limit) run back order,
      congrArg (_ :: ·) reads, writes, refused⟩
  | noRoom transmit unavailable _ ih =>
    obtain ⟨entries, plain, left, order, reads, writes, refused⟩ := ih
    obtain ⟨back, run, same⟩ := recorded_transmit transmit
    rw [same] at left order
    exact ⟨_, _, by rw [left, List.append_assoc]; rfl, .noRoom run unavailable order, reads, writes,
      congrArg (_ :: ·) refused⟩
  | wrote transmit enough length filled send same _ ih =>
    obtain ⟨entries, plain, left, order, reads, writes, refused⟩ := ih
    obtain ⟨back, run, given⟩ := recorded_transmit transmit
    rw [given] at send
    obtain ⟨_, sent, send⟩ := Library.bind_ok_inv send
    cases Library.ok_inj send
    refine ⟨_, _, by rw [left, List.append_assoc, List.append_assoc]; rfl,
      .wrote (write := .fromIp _) run enough length filled sent rfl order, reads, ?_, refused⟩
    simp only [wroteIn, List.filterMap_cons, same] at writes ⊢
    exact congrArg (_ :: ·) writes

#print axioms recorded_order

end StackAccept
