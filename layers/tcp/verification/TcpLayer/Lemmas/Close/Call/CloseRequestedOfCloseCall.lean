import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed

/-! # A CLOSE call puts a CLOSE request in the protocol log

The user's CLOSE (`Entry.user t .close`) projects to the protocol event
`.closeRequested t` (`proj`). `closeRequestedIn_of_closeCall` reads that
through `closeRequestedIn`; `closeRequested_in_proto_of_closeCall` through the
prefixes of the protocol log (`withPrefix`).
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerCloseRequested

/-- A log with a CLOSE call has a CLOSE request in its protocol log. -/
theorem closeRequestedIn_of_closeCall {M : Type} (tr : List (Entry M)) :
    tr.any Entry.closeCall = true → closeRequestedIn (proj tr) = true := by
  intro h
  unfold closeRequestedIn proj
  simp only [List.any_eq_true, List.mem_filterMap] at h ⊢
  obtain ⟨e, he, hcc⟩ := h
  cases e with
  | user t c =>
    cases c <;> simp [Entry.closeCall] at hcc
    exact ⟨.closeRequested t, ⟨.user t .close, he, rfl⟩, rfl⟩
  | _ => simp [Entry.closeCall] at hcc

/-- A log with a CLOSE call has a prefix step of its protocol log that is a
CLOSE request. -/
theorem closeRequested_in_proto_of_closeCall {M : Type} (tr : List (Entry M)) :
    tr.any Entry.closeCall = true →
    (withPrefix (proj tr)).any (fun pe =>
      match pe.2 with | .closeRequested _ => true | _ => false) = true := by
  intro h
  let q : Event → Bool := fun e => match e with | .closeRequested _ => true | _ => false
  have hmem : ∀ (p : List Event), (withPrefix p).any (fun pe => q pe.2) = p.any q := by
    intro p
    induction p using List.reverseRecOn with
    | nil => rfl
    | append_singleton init e ih =>
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append, List.any_append, ih]
      simp
  change (withPrefix (proj tr)).any (fun pe => q pe.2) = true
  rw [hmem]
  exact closeRequestedIn_of_closeCall tr h

end TcpLayerCloseRequested
