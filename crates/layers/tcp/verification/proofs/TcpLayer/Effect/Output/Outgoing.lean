import FictionetLayerTcp.Groups.output_Conn_sack_blocks_cap
import Library
import FictionetLayerTcp.Groups.output_Conn_options
import FictionetLayerTcp.Groups.output_Conn_outgoing

/-! # `Conn::outgoing`, the one place proofs read it

`outgoing` constructs `segment::Outgoing` from `(plan, window)`: setting
`acknowledgment` (`seq::wire(recv.next)` when `ACK` is set, else `0`), applying
ECN/CWR bits (`outgoingBaseFlags`), setting urgent pointer + `URG` when active
past `SND.UNA`, wiring `plan.seq`, and encoding `options`.

`outgoing_effect` states a run as `OutgoingRun`. This is the only file that
unfolds `output.Conn.outgoing`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv ok_inj)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Boolean interpretation of negotiated ECN (`agreed.ecn`). -/
def outgoingEcnOn (self : conn.Conn B E) : Bool :=
  match self.incarnation.agreed.ecn with
  | .Off => false
  | .On => true

/-- Boolean interpretation of local ECN enablement (`ecn.enabled`). -/
def outgoingEcnEnabled (self : conn.Conn B E) : Bool :=
  match self.incarnation.ecn.enabled with
  | .Off => false
  | .On => true

private theorem outgoingEcnOn_off (self : conn.Conn B E)
    (he : self.incarnation.agreed.ecn = .Off) :
    outgoingEcnOn self = false := by
  unfold outgoingEcnOn
  rw [he]

private theorem outgoingEcnOn_on (self : conn.Conn B E)
    (he : self.incarnation.agreed.ecn = .On) :
    outgoingEcnOn self = true := by
  unfold outgoingEcnOn
  rw [he]

private theorem outgoingEcnEnabled_off (self : conn.Conn B E)
    (he1 : self.incarnation.ecn.enabled = .Off) :
    outgoingEcnEnabled self = false := by
  unfold outgoingEcnEnabled
  rw [he1]

private theorem outgoingEcnEnabled_on (self : conn.Conn B E)
    (he1 : self.incarnation.ecn.enabled = .On) :
    outgoingEcnEnabled self = true := by
  unfold outgoingEcnEnabled
  rw [he1]

/-- Flags computed before the urgent-pointer adjustment in `outgoing`. -/
def outgoingBaseFlags (self : conn.Conn B E) (plan : output.Plan) : U8 :=
  if (plan.flags &&& arrive.SYN) != 0#u8 then
    if ((plan.flags &&& arrive.ACK) = 0#u8) && outgoingEcnEnabled self then
      plan.flags ||| (arrive.ECE ||| arrive.CWR)
    else if ((plan.flags &&& arrive.ACK) != 0#u8) && outgoingEcnOn self then
      plan.flags ||| arrive.ECE
    else plan.flags
  else if outgoingEcnOn self then
    let flags1 :=
      if self.incarnation.ecn.ece_owed && ((plan.flags &&& arrive.ACK) != 0#u8) then
        plan.flags ||| arrive.ECE
      else plan.flags
    let endSeq := core.num.U64.saturating_add plan.seq plan.text
    if ((self.incarnation.ecn.cwr_owed && decide (plan.text > 0#u64)) &&
        decide (endSeq > self.incarnation.send.max)) &&
        decide (self.incarnation.send.window > 0#u64) then
      flags1 ||| arrive.CWR
    else flags1
  else plan.flags

/-- Urgent-pointer condition tested by `outgoing`. -/
def outgoingUrgentCond (self : conn.Conn B E) (plan : output.Plan) : Bool :=
  ((self.incarnation.send_cold.urgent_active && ¬ ((plan.flags &&& arrive.SYN) != 0#u8)) &&
    decide (plan.seq ≥ self.incarnation.send.una)) &&
    decide (self.incarnation.send_cold.urgent > plan.seq)

/-- Acknowledgment number chosen by `outgoing`. -/
inductive OutgoingAck (self : conn.Conn B E) (plan : output.Plan) : U32 → Prop
  /-- The `ACK` flag is set: wire `RCV.NXT`. -/
  | ack {ack : U32}
      (has_ack : (plan.flags &&& arrive.ACK != 0#u8) = true)
      (wire_ok : seq.wire self.incarnation.recv.next = ok ack) :
      OutgoingAck self plan ack
  /-- The `ACK` flag is clear: zero. -/
  | no_ack
      (no_ack : (plan.flags &&& arrive.ACK != 0#u8) = false) :
      OutgoingAck self plan 0#u32

/-- `OutgoingAck` is deterministic. -/
theorem OutgoingAck.det {self : conn.Conn B E} {plan : output.Plan} {a1 a2 : U32}
    (h1 : OutgoingAck self plan a1) (h2 : OutgoingAck self plan a2) : a1 = a2 := by
  match h1, h2 with
  | .ack (wire_ok := hw1) .., .ack (wire_ok := hw2) .. =>
    rw [hw1, Result.ok.injEq] at hw2
    exact hw2
  | .ack (has_ack := hy) .., .no_ack (no_ack := hn)
  | .no_ack (no_ack := hn), .ack (has_ack := hy) .. =>
    rw [hy] at hn
    cases hn
  | .no_ack .., .no_ack .. => rfl

/-- Urgent-pointer and `URG`-flag outcome in `outgoing`. -/
inductive OutgoingUrgent (self : conn.Conn B E) (plan : output.Plan) (baseFlags : U8) :
    U8 → U16 → Prop
  /-- Urgent condition is false: keep `baseFlags` and `0`. -/
  | off (cond_false : outgoingUrgentCond self plan = false) :
      OutgoingUrgent self plan baseFlags baseFlags 0#u16
  /-- Urgent condition is true: set `URG` and clamp `urgent - plan.seq` to `65535`. -/
  | on {diff clamped : U64}
      (cond_true : outgoingUrgentCond self plan = true)
      (sub_ok : self.incarnation.send_cold.urgent - plan.seq = ok diff)
      (min_ok : seq.min64 diff 65535#u64 = ok clamped) :
      OutgoingUrgent self plan baseFlags (baseFlags ||| arrive.URG) (UScalar.cast .U16 clamped)

/-- `OutgoingUrgent` is deterministic. -/
theorem OutgoingUrgent.det {self : conn.Conn B E} {plan : output.Plan} {baseFlags f1 f2 : U8}
    {u1 u2 : U16}
    (h1 : OutgoingUrgent self plan baseFlags f1 u1)
    (h2 : OutgoingUrgent self plan baseFlags f2 u2) : f1 = f2 ∧ u1 = u2 := by
  match h1, h2 with
  | .off .., .off .. => exact ⟨rfl, rfl⟩
  | .off (cond_false := hf) .., .on (cond_true := ht) ..
  | .on (cond_true := ht) .., .off (cond_false := hf) .. =>
    rw [hf] at ht
    cases ht
  | .on (sub_ok := hs1) (min_ok := hm1) .., .on (sub_ok := hs2) (min_ok := hm2) .. =>
    rw [hs1, Result.ok.injEq] at hs2
    subst hs2
    rw [hm1, Result.ok.injEq] at hm2
    subst hm2
    exact ⟨rfl, rfl⟩

/-- What a run of `outgoing` answers. -/
inductive OutgoingRun (self : conn.Conn B E) (plan : output.Plan) (window : U16) :
    fictionet_proto_tcp.segment.Outgoing → Prop
  | mk {ack seqWire : U32} {flags : U8} {urgent : U16}
      {opts : fictionet_proto_tcp.segment.Summary}
      (ack_run : OutgoingAck self plan ack)
      (urgent_run : OutgoingUrgent self plan (outgoingBaseFlags self plan) flags urgent)
      (seq_ok : seq.wire plan.seq = ok seqWire)
      (options_ok :
        output.Conn.options iR iM eR eM self plan.flags (plan.text > 0#u64) = ok opts) :
      OutgoingRun self plan window
        { source_port := self.incarnation.ends.local_port
        , destination_port := self.incarnation.ends.remote_port
        , sequence := seqWire
        , acknowledgment := ack
        , flags := flags
        , window := window
        , urgent := urgent
        , options := opts }

/-- `OutgoingRun` is deterministic. -/
theorem OutgoingRun.det {self : conn.Conn B E} {plan : output.Plan} {window : U16}
    {o1 o2 : fictionet_proto_tcp.segment.Outgoing}
    (h1 : OutgoingRun iR iM eR eM self plan window o1)
    (h2 : OutgoingRun iR iM eR eM self plan window o2) : o1 = o2 := by
  match h1, h2 with
  | .mk (ack_run := ha1) (urgent_run := hu1) (seq_ok := hs1) (options_ok := ho1),
    .mk (ack_run := ha2) (urgent_run := hu2) (seq_ok := hs2) (options_ok := ho2) =>
    have ha := OutgoingAck.det ha1 ha2
    have ⟨hf, hu⟩ := OutgoingUrgent.det hu1 hu2
    rw [hs1, Result.ok.injEq] at hs2
    rw [ho1, Result.ok.injEq] at ho2
    subst ha hf hu hs2 ho2
    rfl

private theorem ack_part_to_run {self : conn.Conn B E} {plan : output.Plan} {c1 : conn.Conn B E}
    {ack : U32}
    (h : (if ((plan.flags &&& arrive.ACK) != 0#u8) then do
        let ack1 ← seq.wire self.incarnation.recv.next
        ok (self, ack1)
      else ok (self, 0#u32)) = ok (c1, ack)) :
    c1 = self ∧ OutgoingAck self plan ack := by
  by_cases ha : (plan.flags &&& arrive.ACK != 0#u8) = true
  · simp only [ha, ↓reduceIte] at h
    obtain ⟨w, hw, hok⟩ := bind_ok_inv h
    obtain ⟨hc, hweq⟩ := Prod.mk.inj (ok_inj hok)
    subst hc hweq
    exact ⟨rfl, .ack ha hw⟩
  · have hfa : (plan.flags &&& arrive.ACK != 0#u8) = false := Bool.eq_false_iff.mpr ha
    simp only [hfa, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hc, haeq⟩ := Prod.mk.inj (ok_inj h)
    subst hc haeq
    exact ⟨rfl, .no_ack hfa⟩

private theorem ack_part_of_run {self : conn.Conn B E} {plan : output.Plan} {ack : U32}
    (run : OutgoingAck self plan ack) :
    (if ((plan.flags &&& arrive.ACK) != 0#u8) then do
      let ack1 ← seq.wire self.incarnation.recv.next
      ok (self, ack1)
    else ok (self, 0#u32)) = ok (self, ack) := by
  match run with
  | .ack (has_ack := ha) (wire_ok := hw) =>
    simp only [ha, ↓reduceIte, hw, bind_ok]
  | .no_ack (no_ack := hfa) =>
    simp only [hfa, Bool.false_eq_true, ↓reduceIte]

private theorem flags_if_cps_aux {α : Type _} (self : conn.Conn B E) (plan : output.Plan)
    (ecn_on ecn_enabled : Bool) (hOn : outgoingEcnOn self = ecn_on)
    (hEn : outgoingEcnEnabled self = ecn_enabled)
    (k : conn.Sending → U8 → Result α) :
    (do
      let (s, flags) ←
        if ((plan.flags &&& arrive.SYN) != 0#u8) then do
          let i3 ←
            if (decide ((plan.flags &&& arrive.ACK) = 0#u8)) && ecn_enabled then
              ok (plan.flags ||| (arrive.ECE ||| arrive.CWR))
            else if ((plan.flags &&& arrive.ACK) != 0#u8) && ecn_on then
              ok (plan.flags ||| arrive.ECE)
            else ok plan.flags
          ok (self.incarnation.send, i3)
        else if ecn_on then do
          let flags1 ←
            if self.incarnation.ecn.ece_owed && ((plan.flags &&& arrive.ACK) != 0#u8) then
              ok (plan.flags ||| arrive.ECE)
            else ok plan.flags
          let i4 ←
            if ((self.incarnation.ecn.cwr_owed && (plan.text > 0#u64)) &&
                (core.num.U64.saturating_add plan.seq plan.text > self.incarnation.send.max)) &&
                (self.incarnation.send.window > 0#u64) then
              ok (flags1 ||| arrive.CWR)
            else ok flags1
          ok (self.incarnation.send, i4)
        else ok (self.incarnation.send, plan.flags)
      k s flags) =
      k self.incarnation.send (outgoingBaseFlags self plan) := by
  unfold outgoingBaseFlags
  rw [hOn, hEn]
  cases ecn_on <;> cases ecn_enabled
  · simp only [Bool.and_false]
    by_cases hsyn : ((plan.flags &&& arrive.SYN) != 0#u8) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hsyn),
        ite_eq_left_of_eq_true (h := eq_true hsyn),
        ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true),
        ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true),
        ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true),
        ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true),
        bind_ok, bind_ok, uncurry_apply_pair]
    · rw [ite_eq_right_of_eq_false (h := eq_false hsyn),
        ite_eq_right_of_eq_false (h := eq_false hsyn),
        ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true),
        ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true),
        bind_ok, uncurry_apply_pair]
  · simp only [Bool.and_true, Bool.and_false]
    by_cases hsyn : ((plan.flags &&& arrive.SYN) != 0#u8) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hsyn),
        ite_eq_left_of_eq_true (h := eq_true hsyn)]
      by_cases ha0 : decide (plan.flags &&& arrive.ACK = 0#u8) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true ha0),
          ite_eq_left_of_eq_true (h := eq_true ha0),
          bind_ok, bind_ok, uncurry_apply_pair]
      · rw [ite_eq_right_of_eq_false (h := eq_false ha0),
          ite_eq_right_of_eq_false (h := eq_false ha0),
          ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true),
          ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true),
          bind_ok, bind_ok, uncurry_apply_pair]
    · rw [ite_eq_right_of_eq_false (h := eq_false hsyn),
        ite_eq_right_of_eq_false (h := eq_false hsyn),
        ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true),
        ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true),
        bind_ok, uncurry_apply_pair]
  · simp only [Bool.and_false, Bool.and_true]
    by_cases hsyn : ((plan.flags &&& arrive.SYN) != 0#u8) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hsyn),
        ite_eq_left_of_eq_true (h := eq_true hsyn),
        ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true),
        ite_eq_right_of_eq_false (h := eq_false Bool.false_ne_true)]
      by_cases ha1 : ((plan.flags &&& arrive.ACK) != 0#u8) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true ha1),
          ite_eq_left_of_eq_true (h := eq_true ha1),
          bind_ok, bind_ok, uncurry_apply_pair]
      · rw [ite_eq_right_of_eq_false (h := eq_false ha1),
          ite_eq_right_of_eq_false (h := eq_false ha1),
          bind_ok, bind_ok, uncurry_apply_pair]
    · rw [ite_eq_right_of_eq_false (h := eq_false hsyn),
        ite_eq_right_of_eq_false (h := eq_false hsyn),
        ite_true, ite_true]
      by_cases hece : (self.incarnation.ecn.ece_owed && ((plan.flags &&& arrive.ACK) != 0#u8)) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hece),
          ite_eq_left_of_eq_true (h := eq_true hece), bind_ok]
        by_cases hcwr : (((self.incarnation.ecn.cwr_owed && decide (plan.text > 0#u64)) &&
            decide (core.num.U64.saturating_add plan.seq plan.text > self.incarnation.send.max)) &&
            decide (self.incarnation.send.window > 0#u64)) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true hcwr),
            ite_eq_left_of_eq_true (h := eq_true hcwr),
            bind_ok, bind_ok, uncurry_apply_pair]
        · rw [ite_eq_right_of_eq_false (h := eq_false hcwr),
            ite_eq_right_of_eq_false (h := eq_false hcwr),
            bind_ok, bind_ok, uncurry_apply_pair]
      · rw [ite_eq_right_of_eq_false (h := eq_false hece),
          ite_eq_right_of_eq_false (h := eq_false hece), bind_ok]
        by_cases hcwr : (((self.incarnation.ecn.cwr_owed && decide (plan.text > 0#u64)) &&
            decide (core.num.U64.saturating_add plan.seq plan.text > self.incarnation.send.max)) &&
            decide (self.incarnation.send.window > 0#u64)) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true hcwr),
            ite_eq_left_of_eq_true (h := eq_true hcwr),
            bind_ok, bind_ok, uncurry_apply_pair]
        · rw [ite_eq_right_of_eq_false (h := eq_false hcwr),
            ite_eq_right_of_eq_false (h := eq_false hcwr),
            bind_ok, bind_ok, uncurry_apply_pair]
  · simp only [Bool.and_true]
    by_cases hsyn : ((plan.flags &&& arrive.SYN) != 0#u8) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hsyn),
        ite_eq_left_of_eq_true (h := eq_true hsyn)]
      by_cases ha0 : decide (plan.flags &&& arrive.ACK = 0#u8) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true ha0),
          ite_eq_left_of_eq_true (h := eq_true ha0),
          bind_ok, bind_ok, uncurry_apply_pair]
      · rw [ite_eq_right_of_eq_false (h := eq_false ha0),
          ite_eq_right_of_eq_false (h := eq_false ha0)]
        by_cases ha1 : ((plan.flags &&& arrive.ACK) != 0#u8) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true ha1),
            ite_eq_left_of_eq_true (h := eq_true ha1),
            bind_ok, bind_ok, uncurry_apply_pair]
        · rw [ite_eq_right_of_eq_false (h := eq_false ha1),
            ite_eq_right_of_eq_false (h := eq_false ha1),
            bind_ok, bind_ok, uncurry_apply_pair]
    · rw [ite_eq_right_of_eq_false (h := eq_false hsyn),
        ite_eq_right_of_eq_false (h := eq_false hsyn),
        ite_true, ite_true]
      by_cases hece : (self.incarnation.ecn.ece_owed && ((plan.flags &&& arrive.ACK) != 0#u8)) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hece),
          ite_eq_left_of_eq_true (h := eq_true hece), bind_ok]
        by_cases hcwr : (((self.incarnation.ecn.cwr_owed && decide (plan.text > 0#u64)) &&
            decide (core.num.U64.saturating_add plan.seq plan.text > self.incarnation.send.max)) &&
            decide (self.incarnation.send.window > 0#u64)) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true hcwr),
            ite_eq_left_of_eq_true (h := eq_true hcwr),
            bind_ok, bind_ok, uncurry_apply_pair]
        · rw [ite_eq_right_of_eq_false (h := eq_false hcwr),
            ite_eq_right_of_eq_false (h := eq_false hcwr),
            bind_ok, bind_ok, uncurry_apply_pair]
      · rw [ite_eq_right_of_eq_false (h := eq_false hece),
          ite_eq_right_of_eq_false (h := eq_false hece), bind_ok]
        by_cases hcwr : (((self.incarnation.ecn.cwr_owed && decide (plan.text > 0#u64)) &&
            decide (core.num.U64.saturating_add plan.seq plan.text > self.incarnation.send.max)) &&
            decide (self.incarnation.send.window > 0#u64)) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true hcwr),
            ite_eq_left_of_eq_true (h := eq_true hcwr),
            bind_ok, bind_ok, uncurry_apply_pair]
        · rw [ite_eq_right_of_eq_false (h := eq_false hcwr),
            ite_eq_right_of_eq_false (h := eq_false hcwr),
            bind_ok, bind_ok, uncurry_apply_pair]

private theorem urgent_part_to_run {self : conn.Conn B E} {plan : output.Plan}
    {baseFlags flags : U8} {urgent : U16}
    (h : (if (((self.incarnation.send_cold.urgent_active && (¬ ((plan.flags &&& arrive.SYN) != 0#u8))) &&
        (plan.seq >= self.incarnation.send.una)) && (self.incarnation.send_cold.urgent > plan.seq)) then do
        let i2 ← self.incarnation.send_cold.urgent - plan.seq
        let i3 ← seq.min64 i2 65535#u64
        ok (baseFlags ||| arrive.URG, UScalar.cast .U16 i3)
      else ok (baseFlags, 0#u16)) = ok (flags, urgent)) :
    OutgoingUrgent self plan baseFlags flags urgent := by
  by_cases hc : outgoingUrgentCond self plan = true
  · have hc' : (((self.incarnation.send_cold.urgent_active &&
        (¬ ((plan.flags &&& arrive.SYN) != 0#u8))) &&
        (plan.seq >= self.incarnation.send.una)) &&
        (self.incarnation.send_cold.urgent > plan.seq)) = true := hc
    simp only [hc', ↓reduceIte] at h
    obtain ⟨diff, hd, h1⟩ := bind_ok_inv h
    obtain ⟨clamped, hm, h2⟩ := bind_ok_inv h1
    obtain ⟨hf, hu⟩ := Prod.mk.inj (ok_inj h2)
    subst hf hu
    exact .on hc hd hm
  · have hfc : outgoingUrgentCond self plan = false := Bool.eq_false_iff.mpr hc
    have hfc' : (((self.incarnation.send_cold.urgent_active &&
        (¬ ((plan.flags &&& arrive.SYN) != 0#u8))) &&
        (plan.seq >= self.incarnation.send.una)) &&
        (self.incarnation.send_cold.urgent > plan.seq)) = false := hfc
    simp only [hfc', Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨hf, hu⟩ := Prod.mk.inj (ok_inj h)
    subst hf hu
    exact .off hfc

private theorem urgent_part_of_run {self : conn.Conn B E} {plan : output.Plan}
    {baseFlags flags : U8} {urgent : U16}
    (run : OutgoingUrgent self plan baseFlags flags urgent) :
    (if (((self.incarnation.send_cold.urgent_active && (¬ ((plan.flags &&& arrive.SYN) != 0#u8))) &&
        (plan.seq >= self.incarnation.send.una)) && (self.incarnation.send_cold.urgent > plan.seq)) then do
        let i2 ← self.incarnation.send_cold.urgent - plan.seq
        let i3 ← seq.min64 i2 65535#u64
        ok (baseFlags ||| arrive.URG, UScalar.cast .U16 i3)
      else ok (baseFlags, 0#u16)) = ok (flags, urgent) := by
  match run with
  | .off (cond_false := hfc) =>
    have hfc' : (((self.incarnation.send_cold.urgent_active &&
        (¬ ((plan.flags &&& arrive.SYN) != 0#u8))) &&
        (plan.seq >= self.incarnation.send.una)) &&
        (self.incarnation.send_cold.urgent > plan.seq)) = false := hfc
    simp only [hfc', Bool.false_eq_true, ↓reduceIte]
  | .on (cond_true := hc) (sub_ok := hd) (min_ok := hm) =>
    have hc' : (((self.incarnation.send_cold.urgent_active &&
        (¬ ((plan.flags &&& arrive.SYN) != 0#u8))) &&
        (plan.seq >= self.incarnation.send.una)) &&
        (self.incarnation.send_cold.urgent > plan.seq)) = true := hc
    simp only [hc', ↓reduceIte, hd, bind_ok, hm]

private theorem outgoing_body_case_conn {self : conn.Conn B E} {e e1 : conn.Ecn}
    (he : self.incarnation.agreed.ecn = e) (he1 : self.incarnation.ecn.enabled = e1) :
    ({ self with
        incarnation :=
          { self.incarnation with
            agreed := { self.incarnation.agreed with ecn := e },
            send := self.incarnation.send,
            ecn := { self.incarnation.ecn with enabled := e1 } } } : conn.Conn B E) = self := by
  have hagree : { self.incarnation.agreed with ecn := e } = self.incarnation.agreed := by rw [← he]
  have hecn : { self.incarnation.ecn with enabled := e1 } = self.incarnation.ecn := by rw [← he1]
  rw [hagree, hecn]

private theorem outgoing_body_rewrite (self : conn.Conn B E) (plan : output.Plan) (window : U16)
    (ack : U32) (hack : OutgoingAck self plan ack) :
    output.Conn.outgoing iR iM eR eM self plan window = (do
      let (flags1, urgent) ←
        if (((self.incarnation.send_cold.urgent_active &&
            (¬ ((plan.flags &&& arrive.SYN) != 0#u8))) &&
            (plan.seq >= self.incarnation.send.una)) &&
            (self.incarnation.send_cold.urgent > plan.seq)) then do
          let i2 ← self.incarnation.send_cold.urgent - plan.seq
          let i3 ← seq.min64 i2 65535#u64
          ok (outgoingBaseFlags self plan ||| arrive.URG, UScalar.cast .U16 i3)
        else ok (outgoingBaseFlags self plan, 0#u16)
      let i2 ← seq.wire plan.seq
      let s1 ←
        output.Conn.options iR iM eR eM self plan.flags (plan.text > 0#u64)
      ok
        {
          source_port := self.incarnation.ends.local_port
          destination_port := self.incarnation.ends.remote_port
          sequence := i2
          acknowledgment := ack
          flags := flags1
          window := window
          urgent := urgent
          options := s1
        }) := by
  unfold output.Conn.outgoing
  simp only [lift, bind_ok, ack_part_of_run hack, uncurry_apply_pair]
  split
  · rename_i he
    rw [bind_ok, uncurry_apply_pair]
    split
    · rename_i he1
      rw [bind_ok, uncurry_apply_pair,
        flags_if_cps_aux self plan false false (outgoingEcnOn_off self he) (outgoingEcnEnabled_off self he1),
        outgoing_body_case_conn he he1]
    · rename_i he1
      rw [bind_ok, uncurry_apply_pair,
        flags_if_cps_aux self plan false true (outgoingEcnOn_off self he) (outgoingEcnEnabled_on self he1),
        outgoing_body_case_conn he he1]
  · rename_i he
    rw [bind_ok, uncurry_apply_pair]
    split
    · rename_i he1
      rw [bind_ok, uncurry_apply_pair,
        flags_if_cps_aux self plan true false (outgoingEcnOn_on self he) (outgoingEcnEnabled_off self he1),
        outgoing_body_case_conn he he1]
    · rename_i he1
      rw [bind_ok, uncurry_apply_pair,
        flags_if_cps_aux self plan true true (outgoingEcnOn_on self he) (outgoingEcnEnabled_on self he1),
        outgoing_body_case_conn he he1]

theorem outgoing_to_run {self : conn.Conn B E} {plan : output.Plan} {window : U16}
    {res : fictionet_proto_tcp.segment.Outgoing}
    (h : output.Conn.outgoing iR iM eR eM self plan window = ok res) :
    OutgoingRun iR iM eR eM self plan window res := by
  have h' := h
  unfold output.Conn.outgoing at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨c1, ack⟩, hc1, _⟩ := bind_ok_inv h
  obtain ⟨rfl, hack⟩ := ack_part_to_run hc1
  rw [outgoing_body_rewrite iR iM eR eM c1 plan window ack hack] at h'
  obtain ⟨⟨flags, urgent⟩, hurg, h1⟩ := bind_ok_inv h'
  have hurgRun := urgent_part_to_run hurg
  simp only [uncurry_apply_pair] at h1
  obtain ⟨seqWire, hseq, h2⟩ := bind_ok_inv h1
  obtain ⟨opts, hopts, h3⟩ := bind_ok_inv h2
  have hres := ok_inj h3
  subst hres
  exact .mk hack hurgRun hseq hopts

theorem outgoing_of_run {self : conn.Conn B E} {plan : output.Plan} {window : U16}
    {res : fictionet_proto_tcp.segment.Outgoing}
    (run : OutgoingRun iR iM eR eM self plan window res) :
    output.Conn.outgoing iR iM eR eM self plan window = ok res := by
  match run with
  | .mk (ack_run := hack) (urgent_run := hurg) (seq_ok := hseq) (options_ok := hopts) =>
    rw [outgoing_body_rewrite iR iM eR eM self plan window _ hack,
      urgent_part_of_run hurg, bind_ok, uncurry_apply_pair, hseq, bind_ok, hopts, bind_ok]

/-- The effect lemma of `outgoing`, the only proof that unfolds it. -/
theorem outgoing_effect (self : conn.Conn B E) (plan : output.Plan) (window : U16)
    (res : fictionet_proto_tcp.segment.Outgoing) :
    output.Conn.outgoing iR iM eR eM self plan window = ok res ↔
      OutgoingRun iR iM eR eM self plan window res :=
  ⟨outgoing_to_run iR iM eR eM, outgoing_of_run iR iM eR eM⟩

end TcpEffect
