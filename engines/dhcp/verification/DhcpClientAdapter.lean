import DhcpClientRuns
import DhcpClientReceived

/-! # The receive obligations

The adapter's `receive` (`Interface.Client.receive`) over the translated
`Received::new`, with the payload as a byte slice (`B := Slice U8`):

* `receive_sound` (`ClientObligations.receiveSound`): a received message
  is the engine message of a deliverable payload's reading.
* `receive_conforming` (`ClientObligations.receiveConforming`): a
  conforming payload is received, when it fits a slice (decision 1: inputs
  fit in memory, at most `Usize.max` octets; a UDP payload is at most
  65507).

The send obligations rest on the encoder lane (decision 9): they hold for
any encoder with `Dhcp.Interface.CodecObligations` through the spec's
`clientDatagram_of_codec`, until a Rust encoder exists. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

open Examples (sliceRef readSlice)

/-- An octet as a translated `u8`. -/
def toW (x : UInt8) : U8 := ⟨x.toBitVec⟩

/-- A payload as a translated byte slice. -/
def sliceOf (b : Dhcp.Bytes) (h : b.length ≤ Usize.max) : Slice U8 :=
  Slice.from (b.map toW) (by simpa using h)

theorem wire_sliceOf (b : Dhcp.Bytes) (h : b.length ≤ Usize.max) :
    DhcpDecode.wire (sliceOf b h) = b := by
  simp only [DhcpDecode.wire, sliceOf, Slice.from_val, List.map_map]
  conv => rhs; rw [← List.map_id b]
  rfl

open Classical in
/-- The adapter's receive: the engine message of the received message the
translated `Received::new` returns for the payload; none when it returns
none, or for a payload longer than a slice holds. (`Result` is not an
inductive type, so the message is named by choice; `received_new_spec`
says `Received::new` always returns.) -/
noncomputable def receive (b : Dhcp.Bytes) : Option DhcpEngineSpec.Message :=
  if h : b.length ≤ Usize.max then
    if hx : ∃ m, Received.new sliceRef (sliceOf b h) = ok (some m) then
      some (readSlice hx.choose)
    else none
  else none

/-- `receiveSound`. -/
theorem receive_sound (b : Dhcp.Bytes) (m : DhcpEngineSpec.Message) (hr : receive b = some m) :
    ∃ w, DhcpEngineSpec.Interface.Deliverable b w ∧
      DhcpEngineSpec.Interface.ofWire w = some m := by
  unfold receive at hr
  split at hr
  · next h =>
    split at hr
    · next hx =>
      obtain ⟨ret, hn, hm⟩ := received_new_spec (inst := sliceRef) (bytes := id) (fun _ => rfl)
        (sliceOf b h)
      have he := hn.symm.trans hx.choose_spec
      simp only [ok.injEq] at he
      subst he
      simp only [Option.some.injEq] at hr
      subst hr
      obtain ⟨-, hd, hdel⟩ := hm
      refine ⟨wireOf id hx.choose, ?_, msgOf_wire hd⟩
      simpa [wire_sliceOf] using hdel
    · cases hr
  · cases hr

/-- `receiveConforming`, for a payload that fits a slice. -/
theorem receive_conforming (b : Dhcp.Bytes) (w : Dhcp.Message) (m : DhcpEngineSpec.Message)
    (hlen : b.length ≤ Usize.max) (hc : Dhcp.Conforms b w)
    (hw : DhcpEngineSpec.Interface.ofWire w = some m) : receive b = some m := by
  have hdel := DhcpEngineSpec.Interface.Deliverable.of_conforms hc
  obtain ⟨ret, hn, hm⟩ := received_new_spec (inst := sliceRef) (bytes := id) (fun _ => rfl)
    (sliceOf b hlen)
  cases ret with
  | none => exact absurd (by simpa [wire_sliceOf] using hdel) (hm w)
  | some m' =>
    obtain ⟨-, hd, hdel'⟩ := hm
    replace hdel' : DhcpEngineSpec.Interface.Deliverable b (wireOf id m') := by
      simpa [wire_sliceOf] using hdel'
    obtain ⟨rd, hrd, hmsg, -⟩ := hdel
    obtain ⟨rd', hrd', hmsg', -⟩ := hdel'
    rw [hrd] at hrd'
    cases hrd'
    have hww : wireOf id m' = w := hmsg'.symm.trans hmsg
    have hm' := msgOf_wire hd
    rw [hww, hw] at hm'
    simp only [Option.some.injEq] at hm'
    unfold receive
    split
    · split
      · next _ hx =>
        have he := hn.symm.trans hx.choose_spec
        simp only [ok.injEq, Option.some.injEq] at he
        rw [← he, hm']
      · next _ hx => exact absurd ⟨m', hn⟩ hx
    · next h => exact absurd hlen h

end DhcpClient

#print axioms DhcpClient.receive_sound
#print axioms DhcpClient.receive_conforming
