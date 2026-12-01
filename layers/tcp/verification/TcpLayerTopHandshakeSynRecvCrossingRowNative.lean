import TcpLayerTopHandshakeSynRecvCrossingArm
import TcpLayerTopHandshakeConnSpecs

/-! # The SYN-RECEIVED crossing SYN,ACK: what `crossing_syn_ack` takes

On a row marked `Arrived`, the first crossed SYN,ACK settles the crossing.
It may set the window shifts from the peer offer and local receive buffer,
or disable ECN. The row keeps its Timestamp agreement and MSS.

`crossing_syn_ack_take` gives the resulting row as an update and states
when the two options change.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpProtoSpec.HostCalls (tcpShiftFor)
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeSynRecvCrossingRowNative

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether `crossing_syn_ack` turns ECN off: the segment is a SYN that is not
an ECN-setup SYN,ACK (RFC 3168 section 6.1.1: ECE set and CWR clear). -/
def EcnTurnsOff (sg : arrive.Seg) : Prop :=
  (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true ∧
    ¬((TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true ∧
      (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr = false)

/-- Whether `crossing_syn_ack` turns window scaling on. -/
def WsTurns (c : conn.Conn B E) (ws : Option U8) : Prop :=
  c.incarnation.agreed.scaling = .Off ∧ ws.isSome = true

theorem ring_capacity_val (lw : PoolProofs.Lawful iR iM) (r : ring.Ring B) :
    ∃ cap : Usize, ring.Ring.capacity iR iM r = ok cap ∧ cap.val = (lw.view r.storage).length := by
  unfold ring.Ring.capacity
  rw [lw.as_ref, bind_ok]
  exact ⟨_, rfl, Slice.len_val _⟩

/-- `crossing_syn_ack` on a row marked `Arrived`. -/
theorem crossing_syn_ack_take (lw : PoolProofs.Lawful iR iM) (c c' : conn.Conn B E)
    (sg : arrive.Seg) (ws : Option U8)
    (arrived : c.incarnation.send_cold.crossing = .Arrived)
    (h : arrive.Conn.crossing_syn_ack iR iM eR eM c sg ws = ok c') :
    c' = { c with incarnation := { c.incarnation with
      agreed := { c.incarnation.agreed with
        send_shift := c'.incarnation.agreed.send_shift
        receive_shift := c'.incarnation.agreed.receive_shift
        scaling := c'.incarnation.agreed.scaling
        ecn := c'.incarnation.agreed.ecn }
      ecn := { c.incarnation.ecn with ece_owed := c'.incarnation.ecn.ece_owed }
      send_cold := { c.incarnation.send_cold with crossing := .Settled }
      cold_mask := c'.incarnation.cold_mask } } ∧
    (EcnTurnsOff sg → c'.incarnation.agreed.ecn = .Off ∧ c'.incarnation.ecn.ece_owed = false) ∧
    (¬ EcnTurnsOff sg → c'.incarnation.agreed.ecn = c.incarnation.agreed.ecn ∧
      c'.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed) ∧
    (WsTurns c ws → ∃ sh, ws = some sh ∧ c'.incarnation.agreed.scaling = .On ∧
      c'.incarnation.agreed.send_shift = (if sh > 14#u8 then 14#u8 else sh) ∧
      c'.incarnation.agreed.receive_shift.val ≤ 14 ∧
      c'.incarnation.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv_buffer.storage).length) ∧
    (¬ WsTurns c ws → c'.incarnation.agreed.scaling = c.incarnation.agreed.scaling ∧
      c'.incarnation.agreed.send_shift = c.incarnation.agreed.send_shift ∧
      c'.incarnation.agreed.receive_shift = c.incarnation.agreed.receive_shift) ∧
    c'.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
      c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val ∧
    ColdMaskSound c' := by
  unfold arrive.Conn.crossing_syn_ack at h
  rw [arrived] at h
  simp only [bind_ok] at h
  -- The ECN part (RFC 3168 section 6.1.1).
  obtain ⟨f1, hf1, h⟩ := bind_ok_inv h
  obtain ⟨f2, hf2, h⟩ := bind_ok_inv h
  obtain ⟨f3, hf3, h⟩ := bind_ok_inv h
  have hE : arrive.has sg.flags arrive.ECE = ok (TcpProtoSpec.Flags.ofNat sg.flags.val).ece :=
    TcpLayerArrive.has_bit sg.flags _ 6 (by simp [arrive.ECE])
  rw [TcpLayerArrive.has_syn] at hf1
  rw [hE] at hf2
  rw [TcpLayerArrive.has_cwr] at hf3
  obtain rfl := ok_inj hf1
  obtain rfl := ok_inj hf2
  obtain rfl := ok_inj hf3
  obtain ⟨⟨a, es⟩, hae, h⟩ := bind_ok_inv h
  obtain ⟨ha, hes, hoff, hkeep⟩ := TcpLayerTopHandshakeSynRecvCrossingArm.crossing_ecn_choice hae
  have ecnOff : EcnTurnsOff sg → a.ecn = .Off ∧ es.ece_owed = false := fun ht => hoff (by
    unfold EcnTurnsOff at ht
    revert ht
    cases (TcpProtoSpec.Flags.ofNat sg.flags.val).syn <;>
      cases (TcpProtoSpec.Flags.ofNat sg.flags.val).ece <;>
      cases (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr <;> simp)
  have ecnKeep : ¬ EcnTurnsOff sg → a = c.incarnation.agreed ∧ es = c.incarnation.ecn := fun ht =>
    hkeep (fun hp => ht (by
      unfold EcnTurnsOff
      revert hp
      cases (TcpProtoSpec.Flags.ofNat sg.flags.val).syn <;>
        cases (TcpProtoSpec.Flags.ofNat sg.flags.val).ece <;>
        cases (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr <;> simp))
  have hasc : a.scaling = c.incarnation.agreed.scaling := (congrArg (·.scaling) ha).trans rfl
  have hass : a.send_shift = c.incarnation.agreed.send_shift := (congrArg (·.send_shift) ha).trans rfl
  have hars : a.receive_shift = c.incarnation.agreed.receive_shift :=
    (congrArg (·.receive_shift) ha).trans rfl
  obtain ⟨⟨sc, b3⟩, hsc, h⟩ := bind_ok_inv h
  rw [hasc] at hsc
  obtain ⟨⟨i2, i3, s3⟩, hws, h⟩ := bind_ok_inv h
  rw [hass, hars] at hws
  obtain ⟨e, sound⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM _ c' h
  have limited := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_lim iR iM eR eM _ _ h
  -- The window scaling part.
  have hWs : (WsTurns c ws → ∃ sh, ws = some sh ∧ s3 = .On ∧ i2 = (if sh > 14#u8 then 14#u8 else sh) ∧
        i3.val ≤ 14 ∧ i3.val = tcpShiftFor (lw.view c.recv_buffer.storage).length) ∧
      (¬ WsTurns c ws → s3 = c.incarnation.agreed.scaling ∧ i2 = c.incarnation.agreed.send_shift ∧
        i3 = c.incarnation.agreed.receive_shift) := by
    unfold WsTurns
    cases hcs : c.incarnation.agreed.scaling <;> rw [hcs] at hsc <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsc)
    · simp only [↓reduceIte] at hws
      cases ws with
      | none =>
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hws)
        obtain ⟨e2, e3⟩ := Prod.mk.inj e2
        subst e1 e2 e3
        exact ⟨fun hc => absurd hc.2 (by simp), fun _ => ⟨rfl, rfl, rfl⟩⟩
      | some sh =>
        obtain ⟨sh1, hsh1, hws⟩ := bind_ok_inv hws
        obtain ⟨cap, hcap, hws⟩ := bind_ok_inv hws
        obtain ⟨sf, hsf, hws⟩ := bind_ok_inv hws
        obtain ⟨cap', hcap', hcapv⟩ := ring_capacity_val iR iM lw c.recv_buffer
        rw [hcap'] at hcap
        obtain rfl := ok_inj hcap
        obtain ⟨sf', hsf', hle', hsfv⟩ := TcpLayerTopHandshakeConnSpecs.shift_for_spec cap'
        rw [hsf'] at hsf
        obtain rfl := ok_inj hsf
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hws)
        obtain ⟨e2, e3⟩ := Prod.mk.inj e2
        subst e1 e2 e3
        have hsh : sh1 = (if sh > 14#u8 then 14#u8 else sh) := by
          by_cases hc : sh > 14#u8
          · simp only [hc, ↓reduceIte] at hsh1 ⊢
            exact (ok_inj hsh1).symm
          · simp only [hc, ↓reduceIte] at hsh1 ⊢
            exact (ok_inj hsh1).symm
        refine ⟨fun _ => ⟨sh, rfl, rfl, hsh, hle', by rw [hsfv, hcapv]⟩, fun hc => absurd ⟨rfl, rfl⟩ hc⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at hws
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hws)
      obtain ⟨e2, e3⟩ := Prod.mk.inj e2
      subst e1 e2 e3
      exact ⟨fun hc => absurd hc.1 (by simp), fun _ => ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨won, woff⟩ := hWs
  have ess : c'.incarnation.agreed.send_shift = i2 := by rw [e]
  have ers : c'.incarnation.agreed.receive_shift = i3 := by rw [e]
  have esc : c'.incarnation.agreed.scaling = s3 := by rw [e]
  have eae : c'.incarnation.agreed.ecn = a.ecn := by rw [e]
  have eee : c'.incarnation.ecn.ece_owed = es.ece_owed := by rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, limited, sound⟩
  · rw [ess, ers, esc, eae, eee]
    rw [ha, hes] at e
    exact e
  · intro hc
    rw [eae, eee]
    exact ecnOff hc
  · intro hc
    obtain ⟨h1, h2⟩ := ecnKeep hc
    rw [eae, eee, h1, h2]
    exact ⟨rfl, rfl⟩
  · intro hc
    obtain ⟨sh, hsh, h1, h2, h3, h4⟩ := won hc
    exact ⟨sh, hsh, esc.trans h1, ess.trans h2, by rw [ers]; exact h3,
      (congrArg (fun z : U8 => z.val) ers).trans h4⟩
  · intro hc
    obtain ⟨h1, h2, h3⟩ := woff hc
    exact ⟨esc.trans h1, ess.trans h2, ers.trans h3⟩

#print axioms crossing_syn_ack_take

end TcpLayerTopHandshakeSynRecvCrossingRowNative
