import FictionetLayerTcp.Groups.arrive_Conn_crossing_syn_ack
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.SynAckEcn
import Library

/-! # `Conn::crossing_syn_ack`, the one place proofs read it

`crossing_syn_ack self seg` settles a crossing `SYN,ACK` that has arrived
(`Crossing::Arrived`): the crossing is marked settled, and a SYN without the
ECN setup pair (ECE without CWR) turns ECN off and clears an owed ECE
(`crossingSettled`); the cold mask is refreshed. A crossing not arrived is
left as it was (`crossingKept`).

`crossing_syn_ack_effect` states a run as `CrossingSynAckRun`. It is the only
proof that unfolds `arrive.Conn.crossing_syn_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with its crossing written back as it was. -/
def crossingKept (self : conn.Conn B E) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      send_cold := { self.incarnation.send_cold with
        crossing := self.incarnation.send_cold.crossing } } }

/-- Whether the crossing `SYN,ACK` turns ECN off: a SYN without the ECN setup
pair (ECE without CWR). -/
def crossingEcnOff (syn ece cwr : Bool) : Bool := syn && (¬ (ece && (¬ cwr)))

/-- The row a settled crossing hands to `refresh_cold_mask`. -/
def crossingSettled (self : conn.Conn B E) (syn ece cwr : Bool) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      agreed := if crossingEcnOff syn ece cwr then
          { self.incarnation.agreed with ecn := conn.Ecn.Off }
        else self.incarnation.agreed,
      ecn := if crossingEcnOff syn ece cwr then
          { self.incarnation.ecn with ece_owed := false }
        else self.incarnation.ecn,
      send_cold := { self.incarnation.send_cold with crossing := conn.Crossing.Settled } } }

/-- The hold of an ECN-Echo stays. -/
theorem crossingSettled_hold (self : conn.Conn B E) (syn ece cwr : Bool) :
    (crossingSettled self syn ece cwr).incarnation.ecn.timer_hold = self.incarnation.ecn.timer_hold := by
  unfold crossingSettled
  dsimp only
  split <;> rfl

/-- What a run of `arrive.Conn.crossing_syn_ack` answers. -/
inductive CrossingSynAckRun (self : conn.Conn B E) (seg : arrive.Seg) : conn.Conn B E → Prop
  /-- No crossing `SYN,ACK` has arrived: the row as it was. -/
  | kept (notArrived : self.incarnation.send_cold.crossing ≠ conn.Crossing.Arrived) :
      CrossingSynAckRun self seg (crossingKept self)
  /-- A crossing `SYN,ACK` has arrived: settled, the cold mask refreshed. -/
  | settled {syn ece cwr : Bool} {out : conn.Conn B E}
      (arrived : self.incarnation.send_cold.crossing = conn.Crossing.Arrived)
      (synFlag : arrive.has seg.flags arrive.SYN = ok syn)
      (eceFlag : arrive.has seg.flags arrive.ECE = ok ece)
      (cwrFlag : arrive.has seg.flags arrive.CWR = ok cwr)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM (crossingSettled self syn ece cwr) = ok out) :
      CrossingSynAckRun self seg out

theorem crossing_syn_ack_effect (self : conn.Conn B E) (seg : arrive.Seg) (out : conn.Conn B E) :
    arrive.Conn.crossing_syn_ack iR iM eR eM self seg = ok out ↔
      CrossingSynAckRun iR iM eR eM self seg out := by
  unfold arrive.Conn.crossing_syn_ack
  constructor
  · intro h
    cases hc : self.incarnation.send_cold.crossing
    case Arrived =>
      simp only [hc, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
      obtain ⟨syn, synFlag, h⟩ := Library.bind_ok_inv h
      cases syn with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at h
        exact .settled hc synFlag (TcpLayerHas.has_eq _ _) (TcpLayerHas.has_eq _ _) h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨mid, turned, h⟩ := Library.bind_ok_inv h
        obtain ⟨ece, cwr, eceFlag, cwrFlag, rfl⟩ :=
          (syn_ack_ecn_effect iR iM eR eM _ seg mid).mp turned
        refine .settled hc synFlag eceFlag cwrFlag ?_
        cases ece <;> cases cwr <;> exact h
    all_goals
      simp only [hc, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      cases Library.ok_inj h
      have kept := CrossingSynAckRun.kept (iR := iR) (iM := iM) (eR := eR) (eM := eM)
        (self := self) (seg := seg) (by simp [hc])
      simpa only [crossingKept, hc] using kept
  · intro run
    cases run with
    | kept notArrived =>
      cases hc : self.incarnation.send_cold.crossing
      case Arrived => exact absurd hc notArrived
      all_goals simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        crossingKept, hc]
    | @settled syn ece cwr _ arrived synFlag eceFlag cwrFlag refresh =>
      simp only [arrived, synFlag, bind_ok, uncurry_apply_pair, ↓reduceIte]
      cases syn with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        exact refresh
      | true =>
        have turned := (syn_ack_ecn_effect iR iM eR eM
          { self with incarnation := { self.incarnation with
              send_cold := { self.incarnation.send_cold with crossing := conn.Crossing.Settled } } }
          seg _).mpr ⟨ece, cwr, eceFlag, cwrFlag, rfl⟩
        simp only [↓reduceIte, turned, bind_ok]
        cases ece <;> cases cwr <;> exact refresh

/-- A run on an arrived crossing. -/
theorem crossing_syn_ack_settled {self : conn.Conn B E} {seg : arrive.Seg} {out : conn.Conn B E}
    (arrived : self.incarnation.send_cold.crossing = conn.Crossing.Arrived)
    (h : arrive.Conn.crossing_syn_ack iR iM eR eM self seg = ok out) :
    ∃ syn ece cwr, arrive.has seg.flags arrive.SYN = ok syn ∧
      arrive.has seg.flags arrive.ECE = ok ece ∧ arrive.has seg.flags arrive.CWR = ok cwr ∧
      conn.Conn.refresh_cold_mask iR iM eR eM (crossingSettled self syn ece cwr) = ok out := by
  cases (crossing_syn_ack_effect iR iM eR eM self seg out).mp h with
  | kept notArrived => exact absurd arrived notArrived
  | settled _ synFlag eceFlag cwrFlag refresh => exact ⟨_, _, _, synFlag, eceFlag, cwrFlag, refresh⟩

end TcpEffect
