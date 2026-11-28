import TcpLayerTopHandshakeSynRecvCrossingArm
import TcpLayerTopHandshakeConnSpecs

/-! # The SYN-RECEIVED crossing SYN,ACK: what `crossing_syn_ack` takes

RFC 7323 sections 2.2 and 3.2: the first SYN,ACK crossing our SYN completes
the negotiation the crossed initial SYNs left open. On a row marked
`Arrived`, `crossing_syn_ack` settles the marker and

* turns Timestamps on when our SYN offered them, they are off, and the
  SYN,ACK carries a TSopt: TS.Recent is its TSval, recorded now, the Karn
  marker is dropped, and SendMSS and the congestion MSS lose the 12 octets of
  the option (`sub0`);
* turns window scaling on when it is off and the SYN,ACK carries a Window
  Scale option: Snd.Wind.Shift is the option's shift (at most 14),
  Rcv.Wind.Shift the one our receive buffer asks for (`shift_for`).

`crossing_syn_ack_take` states the row it leaves as an update of the row it
runs on, with the two cases of each option.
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

/-- Whether `crossing_syn_ack` turns Timestamps on. -/
def TsTurns (c : conn.Conn B E) (stamps : Option (U32 × U32)) : Prop :=
  TcpLayerUser.connSynTimestampOffer c = true ∧ c.incarnation.agreed.stamps = .Off ∧
    stamps.isSome = true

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
      ts_recent := c'.incarnation.ts_recent
      agreed := { c.incarnation.agreed with
        send_mss := c'.incarnation.agreed.send_mss
        send_shift := c'.incarnation.agreed.send_shift
        receive_shift := c'.incarnation.agreed.receive_shift
        stamps := c'.incarnation.agreed.stamps
        scaling := c'.incarnation.agreed.scaling
        ecn := c'.incarnation.agreed.ecn }
      congestion := { c.incarnation.congestion with
        mss := c'.incarnation.congestion.mss, cwnd := c'.incarnation.congestion.cwnd }
      karn := { c.incarnation.karn with active := c'.incarnation.karn.active }
      ecn := { c.incarnation.ecn with ece_owed := c'.incarnation.ecn.ece_owed }
      recv_cold := { c.incarnation.recv_cold with
        ts_recent_at := c'.incarnation.recv_cold.ts_recent_at }
      send_cold := { c.incarnation.send_cold with crossing := .Settled }
      cold_mask := c'.incarnation.cold_mask } } ∧
    (EcnTurnsOff sg → c'.incarnation.agreed.ecn = .Off ∧ c'.incarnation.ecn.ece_owed = false) ∧
    (¬ EcnTurnsOff sg → c'.incarnation.agreed.ecn = c.incarnation.agreed.ecn ∧
      c'.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed) ∧
    (TsTurns c sg.stamps → ∃ v e, sg.stamps = some (v, e) ∧ c'.incarnation.agreed.stamps = .On ∧
      c'.incarnation.ts_recent = v ∧ c'.incarnation.recv_cold.ts_recent_at = c.now ∧
      c'.incarnation.karn.active = false ∧
      c'.incarnation.agreed.send_mss.val = c.incarnation.agreed.send_mss.val - 12 ∧
      c'.incarnation.congestion.mss.val = c.incarnation.congestion.mss.val - 12) ∧
    (¬ TsTurns c sg.stamps → c'.incarnation.agreed.stamps = c.incarnation.agreed.stamps ∧
      c'.incarnation.ts_recent = c.incarnation.ts_recent ∧
      c'.incarnation.recv_cold.ts_recent_at = c.incarnation.recv_cold.ts_recent_at ∧
      c'.incarnation.karn.active = c.incarnation.karn.active ∧
      c'.incarnation.agreed.send_mss = c.incarnation.agreed.send_mss ∧
      c'.incarnation.congestion.mss = c.incarnation.congestion.mss) ∧
    (WsTurns c ws → ∃ sh, ws = some sh ∧ c'.incarnation.agreed.scaling = .On ∧
      c'.incarnation.agreed.send_shift = (if sh > 14#u8 then 14#u8 else sh) ∧
      c'.incarnation.agreed.receive_shift.val ≤ 14 ∧
      c'.incarnation.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv_buffer.storage).length) ∧
    (¬ WsTurns c ws → c'.incarnation.agreed.scaling = c.incarnation.agreed.scaling ∧
      c'.incarnation.agreed.send_shift = c.incarnation.agreed.send_shift ∧
      c'.incarnation.agreed.receive_shift = c.incarnation.agreed.receive_shift) ∧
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
  have hast : a.stamps = c.incarnation.agreed.stamps := (congrArg (·.stamps) ha).trans rfl
  have hasc : a.scaling = c.incarnation.agreed.scaling := (congrArg (·.scaling) ha).trans rfl
  have hamss : a.send_mss = c.incarnation.agreed.send_mss := (congrArg (·.send_mss) ha).trans rfl
  have hass : a.send_shift = c.incarnation.agreed.send_shift := (congrArg (·.send_shift) ha).trans rfl
  have hars : a.receive_shift = c.incarnation.agreed.receive_shift :=
    (congrArg (·.receive_shift) ha).trans rfl
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  rw [TcpLayerUser.syn_timestamp_offer_readback] at hb1
  have eb1 : b1 = TcpLayerUser.connSynTimestampOffer c := (ok_inj hb1).symm
  subst eb1
  obtain ⟨⟨st, b2⟩, hst, h⟩ := bind_ok_inv h
  rw [hast] at hst
  obtain ⟨⟨i, i1, s1, cg, kr, rc⟩, hts, h⟩ := bind_ok_inv h
  rw [hamss] at hts
  obtain ⟨⟨sc, b3⟩, hsc, h⟩ := bind_ok_inv h
  rw [hasc] at hsc
  obtain ⟨⟨i2, i3, s3⟩, hws, h⟩ := bind_ok_inv h
  rw [hass, hars] at hws
  obtain ⟨e, sound⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM _ c' h
  generalize sg.stamps = stamps at hts ⊢
  -- The Timestamps part.
  have hTs : cg = { c.incarnation.congestion with mss := cg.mss, cwnd := cg.cwnd } ∧
      kr = { c.incarnation.karn with active := kr.active } ∧
      rc = { c.incarnation.recv_cold with ts_recent_at := rc.ts_recent_at } ∧
      (TsTurns c stamps → ∃ v e, stamps = some (v, e) ∧ s1 = .On ∧ i = v ∧
        rc.ts_recent_at = c.now ∧ kr.active = false ∧
        i1.val = c.incarnation.agreed.send_mss.val - 12 ∧
        cg.mss.val = c.incarnation.congestion.mss.val - 12) ∧
      (¬ TsTurns c stamps → s1 = c.incarnation.agreed.stamps ∧ i = c.incarnation.ts_recent ∧
        rc.ts_recent_at = c.incarnation.recv_cold.ts_recent_at ∧
        kr.active = c.incarnation.karn.active ∧ i1 = c.incarnation.agreed.send_mss ∧
        cg.mss = c.incarnation.congestion.mss) := by
    unfold TsTurns
    cases hcs : c.incarnation.agreed.stamps <;> rw [hcs] at hst <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hst)
    · -- Timestamps off.
      cases hoff : TcpLayerUser.connSynTimestampOffer c
      · simp only [hoff, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hts
        have e := (Prod.mk.inj (ok_inj hts))
        obtain ⟨e1, e2⟩ := e
        obtain ⟨e2, e3⟩ := Prod.mk.inj e2
        obtain ⟨e3, e4⟩ := Prod.mk.inj e3
        obtain ⟨e4, e5⟩ := Prod.mk.inj e4
        obtain ⟨e5, e6⟩ := Prod.mk.inj e5
        subst e1 e2 e3 e4 e5 e6
        exact ⟨rfl, rfl, rfl, fun hc => absurd hc.1 (by simp), fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · simp only [hoff, Bool.true_and, ↓reduceIte] at hts
        cases stamps with
        | none =>
          have e := (Prod.mk.inj (ok_inj hts))
          obtain ⟨e1, e2⟩ := e
          obtain ⟨e2, e3⟩ := Prod.mk.inj e2
          obtain ⟨e3, e4⟩ := Prod.mk.inj e3
          obtain ⟨e4, e5⟩ := Prod.mk.inj e4
          obtain ⟨e5, e6⟩ := Prod.mk.inj e5
          subst e1 e2 e3 e4 e5 e6
          exact ⟨rfl, rfl, rfl, fun hc => absurd hc.2.2 (by simp), fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
        | some p =>
          obtain ⟨v, ev⟩ := p
          obtain ⟨j2, hj2, hts⟩ := bind_ok_inv hts
          obtain ⟨j3, hj3, hts⟩ := bind_ok_inv hts
          obtain ⟨cg2, hcg2, hts⟩ := bind_ok_inv hts
          have v2 := TcpLayerCongestion.sub0_val hj2
          have v3 := TcpLayerCongestion.sub0_val hj3
          obtain ⟨cw2, hlow2, -⟩ :=
            TcpLayerCongestion.lowered_before_data_spec c.incarnation.congestion j3
          have hcg2_eq : cg2 = { c.incarnation.congestion with cwnd := cw2, mss := j3 } :=
            ok_inj (hcg2.symm.trans hlow2)
          have e := (Prod.mk.inj (ok_inj hts))
          obtain ⟨e1, e2⟩ := e
          obtain ⟨e2, e3⟩ := Prod.mk.inj e2
          obtain ⟨e3, e4⟩ := Prod.mk.inj e3
          obtain ⟨e4, e5⟩ := Prod.mk.inj e4
          obtain ⟨e5, e6⟩ := Prod.mk.inj e5
          subst e1 e2 e3 e4 e5 e6
          rw [hcg2_eq]
          have h12 : arrive.TIMESTAMPS_LEN.val = 12 := by unfold arrive.TIMESTAMPS_LEN; rfl
          rw [h12] at v2 v3
          exact ⟨rfl, rfl, rfl, fun _ => ⟨v, ev, rfl, rfl, rfl, rfl, rfl, v2, v3⟩,
            fun hc => absurd ⟨rfl, rfl, rfl⟩ hc⟩
    · -- Timestamps on.
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hts
      have e := (Prod.mk.inj (ok_inj hts))
      obtain ⟨e1, e2⟩ := e
      obtain ⟨e2, e3⟩ := Prod.mk.inj e2
      obtain ⟨e3, e4⟩ := Prod.mk.inj e3
      obtain ⟨e4, e5⟩ := Prod.mk.inj e4
      obtain ⟨e5, e6⟩ := Prod.mk.inj e5
      subst e1 e2 e3 e4 e5 e6
      exact ⟨rfl, rfl, rfl, fun hc => absurd hc.2.1 (by simp), fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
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
  obtain ⟨ecg, ekr, erc, ton, toff⟩ := hTs
  obtain ⟨won, woff⟩ := hWs
  have ets : c'.incarnation.ts_recent = i := by rw [e]
  have esm : c'.incarnation.agreed.send_mss = i1 := by rw [e]
  have ess : c'.incarnation.agreed.send_shift = i2 := by rw [e]
  have ers : c'.incarnation.agreed.receive_shift = i3 := by rw [e]
  have est : c'.incarnation.agreed.stamps = s1 := by rw [e]
  have esc : c'.incarnation.agreed.scaling = s3 := by rw [e]
  have ecg' : c'.incarnation.congestion = cg := by rw [e]
  have ekr' : c'.incarnation.karn = kr := by rw [e]
  have erc' : c'.incarnation.recv_cold = rc := by rw [e]
  have eae : c'.incarnation.agreed.ecn = a.ecn := by rw [e]
  have eee : c'.incarnation.ecn.ece_owed = es.ece_owed := by rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, sound⟩
  · rw [ets, esm, ess, ers, est, esc, ecg', ekr', erc', eae, eee]
    rw [ecg, ekr, erc, ha, hes] at e
    exact e
  · intro hc
    rw [eae, eee]
    exact ecnOff hc
  · intro hc
    obtain ⟨h1, h2⟩ := ecnKeep hc
    rw [eae, eee, h1, h2]
    exact ⟨rfl, rfl⟩
  · intro hc
    obtain ⟨v, ev, hsv, h1, h2, h3, h4, h5, h6⟩ := ton hc
    exact ⟨v, ev, hsv, est.trans h1, ets.trans h2,
      (congrArg (fun z : conn.RecvCold => z.ts_recent_at) erc').trans h3,
      (congrArg (fun z : conn.KarnRtt => z.active) ekr').trans h4,
      (congrArg (fun z : U64 => z.val) esm).trans h5,
      (congrArg (fun z : congestion.Congestion => z.mss.val) ecg').trans h6⟩
  · intro hc
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := toff hc
    exact ⟨est.trans h1, ets.trans h2,
      (congrArg (fun z : conn.RecvCold => z.ts_recent_at) erc').trans h3,
      (congrArg (fun z : conn.KarnRtt => z.active) ekr').trans h4, esm.trans h5,
      (congrArg (fun z : congestion.Congestion => z.mss) ecg').trans h6⟩
  · intro hc
    obtain ⟨sh, hsh, h1, h2, h3, h4⟩ := won hc
    exact ⟨sh, hsh, esc.trans h1, ess.trans h2, by rw [ers]; exact h3,
      (congrArg (fun z : U8 => z.val) ers).trans h4⟩
  · intro hc
    obtain ⟨h1, h2, h3⟩ := woff hc
    exact ⟨esc.trans h1, ess.trans h2, ers.trans h3⟩

#print axioms crossing_syn_ack_take

end TcpLayerTopHandshakeSynRecvCrossingRowNative
