import Library
import RouterAcceptance.Planted.Conflicts
import RouterAcceptance.Planted.Waits
import RouterAcceptance.Planted.Good

/-! # Planted conflict-filter witnesses

On the same four-poll Ethernet/bare-IP IPv6 scenario:
* ignoring a valid conflicting Neighbor Advertisement to all-nodes (`ff02::1`) and waiting past one second is
  refused by containment;
* ignoring a valid conflicting Neighbor Solicitation to solicited-node (`ff02::1:ff00:1`) and waiting past one
  second is refused by containment;
* receiving a valid Neighbor Advertisement addressed to another station's unicast MAC does not trigger a conflict,
  so the port's IPv6 address stays under test and waiting up to three seconds is allowed by containment. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable (random : fictionet_router.interface.LinkSecrets)

/-- Peer station hardware address on port 0. -/
def peerMac0 : Octets := [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 9#u8]

/-- Another station's unicast hardware address, distinct from port 0's `[2, 0, 0, 0, 0, 1]`. -/
def otherStationMac : Octets := [2#u8, 0#u8, 0#u8, 0#u8, 9#u8, 9#u8]

/-- Valid conflicting Neighbor Advertisement targeting `own0`, sent to all-nodes `ff02::1`. -/
def conflictNaAllNodes : Octets :=
  ether [0x33#u8, 0x33#u8, 0#u8, 0#u8, 0#u8, 1#u8] peerMac0 0x86dd ++
    header6 0 24 255 peer0 allNodes6 ++
    [136#u8, 0#u8, 253#u8, 44#u8, 0x20#u8, 0#u8, 0#u8, 0#u8] ++ own0

/-- Valid conflicting Neighbor Advertisement targeting `own0`, sent to all-routers `ff02::2`. -/
def conflictNaAllRouters : Octets :=
  ether [0x33#u8, 0x33#u8, 0#u8, 0#u8, 0#u8, 2#u8] peerMac0 0x86dd ++
    header6 0 24 255 peer0 allRouters6 ++
    [136#u8, 0#u8, 253#u8, 43#u8, 0x20#u8, 0#u8, 0#u8, 0#u8] ++ own0

/-- Valid conflicting Neighbor Solicitation targeting `own0`, from `::` to `solicitedNode own0`. -/
def conflictNsSolNode : Octets :=
  ether [0x33#u8, 0x33#u8, 0xff#u8, 0#u8, 0#u8, 1#u8] peerMac0 0x86dd ++
    header6 0 24 255 (Wire.beBytes 16 0) (solicitedNode own0) ++
    [135#u8, 0#u8, 76#u8, 237#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ own0

/-- Same valid Neighbor Advertisement targeting `own0`, addressed to another station's unicast MAC. -/
def otherMacNaFrame : Octets :=
  ether otherStationMac peerMac0 0x86dd ++
    header6 0 24 255 peer0 allNodes6 ++
    [136#u8, 0#u8, 253#u8, 44#u8, 0x20#u8, 0#u8, 0#u8, 0#u8] ++ own0

/-- Valid Neighbor Advertisement teaching `peer0`'s hardware address `peerMac0`. -/
def naPeer0 : Octets :=
  ether [0x33#u8, 0x33#u8, 0#u8, 0#u8, 0#u8, 1#u8] peerMac0 0x86dd ++
    header6 0 32 255 peer0 allNodes6 ++
    [136#u8, 0#u8, 249#u8, 18#u8, 0x20#u8, 0#u8, 0#u8, 0#u8] ++ peer0 ++ [2#u8, 1#u8] ++ peerMac0

/-- UDP over IPv6 from `peer0` to `peer1`, Hop Limit 9. -/
def pkt6To1 : Octets :=
  [0x60#u8, 0#u8, 0#u8, 0#u8, 0#u8, 8#u8, 17#u8, 9#u8] ++ peer0 ++ peer1 ++
    [0#u8, 50#u8, 0#u8, 51#u8, 0#u8, 8#u8, 0#u8, 0#u8]

/-- Ethernet frame carrying `pkt6To1` to port 0's station address. -/
def ethPkt6To1 : Octets :=
  ether [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] peerMac0 0x86dd ++ pkt6To1

/-- `pkt6To1` forwarded out port 1 with Hop Limit 8. -/
def passed6To1 : Octets :=
  [0x60#u8, 0#u8, 0#u8, 0#u8, 0#u8, 8#u8, 17#u8, 8#u8] ++ peer0 ++ peer1 ++
    [0#u8, 50#u8, 0#u8, 51#u8, 0#u8, 8#u8, 0#u8, 0#u8]

/-- `pkt6` forwarded out port 0 with Hop Limit 8, in an Ethernet frame to `peerMac0`. -/
def passed6Body : Octets :=
  [0x60#u8, 0#u8, 0#u8, 0#u8, 0#u8, 8#u8, 17#u8, 8#u8] ++ peer1 ++ peer0 ++
    [0#u8, 50#u8, 0#u8, 51#u8, 0#u8, 8#u8, 0#u8, 0#u8]

def passed6Eth : Octets :=
  ether peerMac0 [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] 0x86dd ++ passed6Body

/-- Four-poll run parameterized by the incoming frame `f0` read ahead of `ethPkt6To1` on port 0 and whether a probe
goes out on port 0 in poll 3: poll 1 at `t = 0` reads `f0` and forwards `pkt6To1` while holding `pkt6`; poll 2 at
`1500 ms` waits; poll 3 at `2600 ms` waits (sending `probeFrame` when `probe = true`); poll 4 at `2900 ms` learns
`peer0` and forwards `pkt6` out port 0. -/
def waitsAfterFrame (f0 : Octets) (probe : Bool := false) : Router Unit Unit :=
  replay (mixed6 random) []
    [polled [(0#usize, f0), (0#usize, ethPkt6To1), (1#usize, pkt6)] [(1#usize, passed6To1)],
     later ⟨1500000#u64⟩ [],
     later ⟨2600000#u64⟩ (if probe then [(0#usize, probeFrame)] else []),
     (.poll ⟨2900000#u64⟩, ⟨true, at_ [(0#usize, naPeer0)], at_ [(0#usize, passed6Eth)],
       none, false, fun _ => false, 0⟩)]

def waitsAfterAllNodesConflict : Router Unit Unit := waitsAfterFrame random conflictNaAllNodes true
def waitsAfterAllRoutersConflict : Router Unit Unit := waitsAfterFrame random conflictNaAllRouters true
def waitsAfterSolicitedNodeConflict : Router Unit Unit := waitsAfterFrame random conflictNsSolNode true
def waitsWithoutProbe : Router Unit Unit := waitsAfterFrame random otherMacNaFrame false

/-- Four-poll run where `otherMacNaFrame` is ignored and the router really probes `own0` at `1500 ms`: poll 1 at
`t = 0` reads `otherMacNaFrame` and forwards `pkt6To1` while holding `pkt6`; poll 2 at `1500 ms` sends `probeFrame` on
port 0; poll 3 at `2400 ms` keeps holding `pkt6` while the probe is still less than a second old; poll 4 at `2900 ms`
learns `peer0` and forwards `pkt6` out port 0. -/
def waitsAfterOtherMacNa : Router Unit Unit :=
  replay (mixed6 random) []
    [polled [(0#usize, otherMacNaFrame), (0#usize, ethPkt6To1), (1#usize, pkt6)] [(1#usize, passed6To1)],
     later ⟨1500000#u64⟩ [(0#usize, probeFrame)],
     later ⟨2400000#u64⟩ [],
     (.poll ⟨2900000#u64⟩, ⟨true, at_ [(0#usize, naPeer0)], at_ [(0#usize, passed6Eth)],
       none, false, fun _ => false, 0⟩)]

theorem carried_conflictNaAllNodes :
    Link.Eth.carried (spec conflictNaAllNodes) = some (0x86dd, (spec conflictNaAllNodes).drop 14) := by
  decide +kernel

theorem carried_conflictNaAllRouters :
    Link.Eth.carried (spec conflictNaAllRouters) = some (0x86dd, (spec conflictNaAllRouters).drop 14) := by
  decide +kernel

theorem carried_conflictNsSolNode :
    Link.Eth.carried (spec conflictNsSolNode) = some (0x86dd, (spec conflictNsSolNode).drop 14) := by
  decide +kernel

theorem carried_ethPkt6To1 :
    Link.Eth.carried (spec ethPkt6To1) = some (0x86dd, (spec ethPkt6To1).drop 14) := by
  decide +kernel

theorem carried_naPeer0 :
    Link.Eth.carried (spec naPeer0) = some (0x86dd, (spec naPeer0).drop 14) := by
  decide +kernel

private theorem octets_eq_of_beq' {a b : Octets} (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      simp only [BEq.beq, List.beq, Bool.and_eq_true] at h
      have hxy : x = y := by cases x; cases y; exact congrArg UScalar.mk (eq_of_beq h.1)
      rw [hxy, ih h.2]

private theorem ndMessage_conflictNaAllNodes :
    ndMessage conflictNaAllNodes = some (136, 0x20, peer0, allNodes6, own0, none, false) := by
  have h : (ndMessage conflictNaAllNodes == some (136, 0x20, peer0, allNodes6, own0, none, false)) = true := by
    unfold ndMessage; rw [carried_conflictNaAllNodes]; decide +kernel
  cases hm : ndMessage conflictNaAllNodes with
  | none => rw [hm] at h; cases h
  | some r =>
    rcases r with ⟨k, fl, s, d, t, n, sl⟩
    rw [hm] at h
    change ((k == 136) && ((fl == 0x20) && ((s == peer0) && ((d == allNodes6) &&
      ((t == own0) && ((n == none) && (sl == false))))))) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hk, hfl, hs, hd, ht, hn, hsl⟩ := h
    rw [eq_of_beq hk, eq_of_beq hfl, octets_eq_of_beq' hs, octets_eq_of_beq' hd, octets_eq_of_beq' ht, eq_of_beq hsl]
    cases n with | none => rfl | some _ => cases hn

private theorem ndMessage_conflictNaAllRouters :
    ndMessage conflictNaAllRouters = some (136, 0x20, peer0, allRouters6, own0, none, false) := by
  have h : (ndMessage conflictNaAllRouters == some (136, 0x20, peer0, allRouters6, own0, none, false)) = true := by
    unfold ndMessage; rw [carried_conflictNaAllRouters]; decide +kernel
  cases hm : ndMessage conflictNaAllRouters with
  | none => rw [hm] at h; cases h
  | some r =>
    rcases r with ⟨k, fl, s, d, t, n, sl⟩
    rw [hm] at h
    change ((k == 136) && ((fl == 0x20) && ((s == peer0) && ((d == allRouters6) &&
      ((t == own0) && ((n == none) && (sl == false))))))) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hk, hfl, hs, hd, ht, hn, hsl⟩ := h
    rw [eq_of_beq hk, eq_of_beq hfl, octets_eq_of_beq' hs, octets_eq_of_beq' hd, octets_eq_of_beq' ht, eq_of_beq hsl]
    cases n with | none => rfl | some _ => cases hn

private theorem ndMessage_conflictNsSolNode :
    ndMessage conflictNsSolNode = some (135, 0, Wire.beBytes 16 0, solicitedNode own0, own0, none, false) := by
  have h : (ndMessage conflictNsSolNode == some (135, 0, Wire.beBytes 16 0, solicitedNode own0, own0, none, false)) = true := by
    unfold ndMessage; rw [carried_conflictNsSolNode]; decide +kernel
  cases hm : ndMessage conflictNsSolNode with
  | none => rw [hm] at h; cases h
  | some r =>
    rcases r with ⟨k, fl, s, d, t, n, sl⟩
    rw [hm] at h
    change ((k == 135) && ((fl == 0) && ((s == Wire.beBytes 16 0) && ((d == solicitedNode own0) &&
      ((t == own0) && ((n == none) && (sl == false))))))) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hk, hfl, hs, hd, ht, hn, hsl⟩ := h
    rw [eq_of_beq hk, eq_of_beq hfl, octets_eq_of_beq' hs, octets_eq_of_beq' hd, octets_eq_of_beq' ht, eq_of_beq hsl]
    cases n with | none => rfl | some _ => cases hn

theorem conflicts_conflictNaAllNodes {v : View Unit}
    (hports : v.ports = (mixed6 random).map (·.map (·.2))) :
    v.conflicts 0 conflictNaAllNodes own0 = true := by
  have hlist : v.listens6 0 allNodes6 = true := by simp [View.listens6]
  unfold View.conflicts
  rw [hports]
  simp only [mixed6, List.map_cons, List.getElem?_cons_zero, Option.map_some, eth6,
    ndMessage_conflictNaAllNodes, hlist]
  have h1 : (own0.length != 16 || byte own0 0 == 255) = false := by decide
  have h2 : (decide ((1500#usize).val - 14 < 1280) ||
      decide (max ((if (byte conflictNaAllNodes 12 == 0x81 && byte conflictNaAllNodes 13 == 0) = true then 18 else 14) +
        ((1500#usize).val - 14)) 1996 < conflictNaAllNodes.length) ||
      byte conflictNaAllNodes 0 % 2 == 0 && part conflictNaAllNodes 0 6 != [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]) = false := by
    decide +kernel
  have h3 : (own0 == own0 && peer0 != Wire.beBytes 16 1 && byte peer0 0 != 255 && true &&
      ((136 == 135 && peer0 == Wire.beBytes 16 0 && !false &&
          part allNodes6 0 13 == [255#u8, 2#u8] ++ List.replicate 9 0#u8 ++ [1#u8, 255#u8] && !false) ||
        136 == 136 && (byte allNodes6 0 != 255 || 32 / 64 % 2 == 0))) = true := by decide +kernel
  have hmac : (Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]).val =
      [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] := rfl
  simp only [h1, hmac, Bool.false_eq_true, ↓reduceIte, h2]
  exact h3

theorem conflicts_conflictNaAllRouters {v : View Unit}
    (hports : v.ports = (mixed6 random).map (·.map (·.2))) :
    v.conflicts 0 conflictNaAllRouters own0 = true := by
  have hlist : v.listens6 0 allRouters6 = true := by simp [View.listens6]
  unfold View.conflicts
  rw [hports]
  simp only [mixed6, List.map_cons, List.getElem?_cons_zero, Option.map_some, eth6,
    ndMessage_conflictNaAllRouters, hlist]
  have h1 : (own0.length != 16 || byte own0 0 == 255) = false := by decide
  have h2 : (decide ((1500#usize).val - 14 < 1280) ||
      decide (max ((if (byte conflictNaAllRouters 12 == 0x81 && byte conflictNaAllRouters 13 == 0) = true then 18 else 14) +
        ((1500#usize).val - 14)) 1996 < conflictNaAllRouters.length) ||
      byte conflictNaAllRouters 0 % 2 == 0 && part conflictNaAllRouters 0 6 != [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]) = false := by
    decide +kernel
  have h3 : (own0 == own0 && peer0 != Wire.beBytes 16 1 && byte peer0 0 != 255 && true &&
      ((136 == 135 && peer0 == Wire.beBytes 16 0 && !false &&
          part allRouters6 0 13 == [255#u8, 2#u8] ++ List.replicate 9 0#u8 ++ [1#u8, 255#u8] && !false) ||
        136 == 136 && (byte allRouters6 0 != 255 || 32 / 64 % 2 == 0))) = true := by decide +kernel
  have hmac : (Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]).val =
      [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] := rfl
  simp only [h1, hmac, Bool.false_eq_true, ↓reduceIte, h2]
  exact h3

theorem conflicts_conflictNsSolNode {v : View Unit}
    (hports : v.ports = (mixed6 random).map (·.map (·.2)))
    (hnf : (0, own0) ∉ v.failed) :
    v.conflicts 0 conflictNsSolNode own0 = true := by
  have hnf_b : (!v.failed.contains (0, own0)) = true := by simp [hnf]
  have hlist : v.listens6 0 (solicitedNode own0) = true := by
    unfold View.listens6
    rw [hports]
    have hown0 : (Array.make 16#usize [0x20#u8, 0x01#u8, 0x0d#u8, 0xb8#u8, 0#u8, 0#u8, 0#u8, 0#u8,
        0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]).val = own0 := rfl
    simp only [mixed6, List.map_cons, List.getElem?_cons_zero, Option.map_some, eth6,
      List.any_cons, List.any_nil, Bool.or_false, addr6, octetsOf, hown0,
      show (solicitedNode own0 == allNodes6) = false by decide,
      show (solicitedNode own0 == allRouters6) = false by decide,
      show (own0.length != 16) = false by decide,
      Bool.false_eq_true, ↓reduceIte, hnf_b, beq_self_eq_true, Bool.and_true, Bool.true_or]
  unfold View.conflicts
  rw [hports]
  simp only [mixed6, List.map_cons, List.getElem?_cons_zero, Option.map_some, eth6,
    ndMessage_conflictNsSolNode, hlist]
  have h1 : (own0.length != 16 || byte own0 0 == 255) = false := by decide
  have h2 : (decide ((1500#usize).val - 14 < 1280) ||
      decide (max ((if (byte conflictNsSolNode 12 == 0x81 && byte conflictNsSolNode 13 == 0) = true then 18 else 14) +
        ((1500#usize).val - 14)) 1996 < conflictNsSolNode.length) ||
      byte conflictNsSolNode 0 % 2 == 0 && part conflictNsSolNode 0 6 != [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]) = false := by
    decide +kernel
  have h3 : (own0 == own0 && Wire.beBytes 16 0 != Wire.beBytes 16 1 && byte (Wire.beBytes 16 0) 0 != 255 && true &&
      ((135 == 135 && Wire.beBytes 16 0 == Wire.beBytes 16 0 && !false &&
          part (solicitedNode own0) 0 13 == [255#u8, 2#u8] ++ List.replicate 9 0#u8 ++ [1#u8, 255#u8] && !false) ||
        135 == 136 && (byte (solicitedNode own0) 0 != 255 || 0 / 64 % 2 == 0))) = true := by decide +kernel
  have hmac : (Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]).val =
      [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] := rfl
  simp only [h1, hmac, Bool.false_eq_true, ↓reduceIte, h2]
  exact h3

theorem conflicts_otherMacNaFrame {v : View Unit}
    (hports : v.ports = (mixed6 random).map (·.map (·.2))) :
    v.conflicts 0 otherMacNaFrame own0 = false := by
  unfold View.conflicts
  rw [hports]
  simp only [mixed6, List.map_cons, List.getElem?_cons_zero, Option.map_some, eth6]
  have h1 : (own0.length != 16 || byte own0 0 == 255) = false := by decide
  have h2 : (decide ((1500#usize).val - 14 < 1280) ||
      decide (max ((if (byte otherMacNaFrame 12 == 0x81 && byte otherMacNaFrame 13 == 0) = true then 18 else 14) +
        ((1500#usize).val - 14)) 1996 < otherMacNaFrame.length) ||
      byte otherMacNaFrame 0 % 2 == 0 && part otherMacNaFrame 0 6 != [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]) = true := by
    decide +kernel
  have hmac : (Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]).val =
      [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] := rfl
  simp only [h1, hmac, Bool.false_eq_true, ↓reduceIte, h2]

private theorem conflicts_ethPkt6To1 {v : View Unit}
    (hports : v.ports = (mixed6 random).map (·.map (·.2))) :
    v.conflicts 0 ethPkt6To1 own0 = false := by
  have hnd : ndMessage ethPkt6To1 = none := by
    unfold ndMessage; rw [carried_ethPkt6To1]; decide +kernel
  unfold View.conflicts; rw [hports]
  simp only [mixed6, List.map_cons, List.getElem?_cons_zero, Option.map_some, eth6, hnd]
  split <;> simp

private theorem conflicts_naPeer0 {v : View Unit}
    (hports : v.ports = (mixed6 random).map (·.map (·.2))) :
    v.conflicts 0 naPeer0 own0 = false := by
  have hnd : (ndMessage naPeer0).map (·.2.2.2.2.1 == own0) ≠ some true := by
    unfold ndMessage; rw [carried_naPeer0]; decide +kernel
  unfold View.conflicts; rw [hports]
  simp only [mixed6, List.map_cons, List.getElem?_cons_zero, Option.map_some, eth6]
  have h1 : (own0.length != 16 || byte own0 0 == 255) = false := by decide
  have h2 : (decide ((1500#usize).val - 14 < 1280) ||
      decide (max ((if (byte naPeer0 12 == 0x81 && byte naPeer0 13 == 0) = true then 18 else 14) +
        ((1500#usize).val - 14)) 1996 < naPeer0.length) ||
      byte naPeer0 0 % 2 == 0 && part naPeer0 0 6 != [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]) = false := by
    decide +kernel
  have hmac : (Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]).val =
      [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] := rfl
  simp only [h1, hmac, Bool.false_eq_true, ↓reduceIte, h2]
  cases hm : ndMessage naPeer0 with
  | none => rfl
  | some r =>
    rcases r with ⟨k, fl, s, d, t, n, sl⟩
    rw [hm] at hnd
    have hne : (t == own0) = false := by
      cases hte : (t == own0)
      · rfl
      · exact absurd (by simp [hte]) hnd
    simp [hne]

/-- An IPv6 UDP packet destined to `dst` (cannot be fabricated as an ICMPv6 router message). -/
def IsUdpTo (dst o : Octets) : Prop :=
  ¬ IsV4 o ∧ 40 ≤ o.length ∧ byte o 6 = 17 ∧ part o 24 16 = dst

private theorem isV4_of_packet4 {v : View Unit} {tos : Nat} {me dest msg out : Octets}
    (hp : v.Packet4 tos me dest msg out) : IsV4 out := by
  obtain ⟨_, _, _, _, rfl, rfl⟩ := hp
  simp [IsV4, byte]

theorem no_udp_of_header6 {tos size hops : Nat} {me dest rest dst : Octets} :
    ¬ IsUdpTo dst (header6 tos size hops me dest ++ rest) := by
  intro h
  have h6 : byte (header6 tos size hops me dest ++ rest) 6 = 58 := by simp [byte, header6, Wire.beBytes]
  have h17 := h.2.2.1; omega

theorem isUdpTo_of_hopLess {dst : Octets} {w : Writer} {p last out : Octets}
    (goes : HopLess w p last out) (h : IsUdpTo dst out) : IsUdpTo dst p := by
  cases goes with
  | @v4 header four _ _ hsame _ _ _ _ =>
    exfalso; apply h.1
    have hpos : 0 < header.length := by
      cases header with
      | nil =>
        have hz : byte [] 0 = byte p 0 := hsame 0 (by decide) (by decide) (by decide) (by decide)
        unfold IsV4 at four; rw [← hz] at four; simp [byte] at four
      | cons _ _ => simp
    have h0 : byte (header ++ body p) 0 = byte header 0 := by
      simp [byte, List.getD_eq_getElem?_getD, List.getElem?_append_left hpos]
    unfold IsV4; rw [h0, hsame 0 (by decide) (by decide) (by decide) (by decide)]; exact four
  | v6 _ _ _ =>
    obtain ⟨v6, long, h6, hdst⟩ := h
    have hget (i : Nat) (hne : i ≠ 7) : byte (p.set 7 (Wire.byte (byte p 7 - 1))) i = byte p i := by
      simp [byte, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]
    refine ⟨by simp only [IsV4, ← hget 0 (by decide)]; exact v6, by simpa using long,
      by rw [← hget 6 (by decide)]; exact h6, ?_⟩
    rw [← hdst]; apply List.ext_getElem (by simp [part])
    intro i hi1 hi2
    simp only [part, List.getElem_take, List.getElem_drop]
    rw [List.getElem_set_ne (by omega)]

theorem step_preserves_not_udp {dst : Octets} {v mid : View Unit} {k : Kept} {out : List Sent} {new : List Kept}
    (step : Step asRouted v k out new mid) (hkn : ¬ IsUdpTo dst k.octets) :
    ∀ x ∈ new, ¬ IsUdpTo dst x.octets := by
  intro x hx
  cases step with
  | received _ shows ans wr =>
    simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at ans
    rw [← ans, shows.changed] at wr; simp only [List.mem_singleton] at hx; subst hx; exact wr ▸ hkn
  | routed _ shows _ _ ans wr =>
    simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at ans
    rw [← ans.1, shows.changed] at wr; simp only [List.mem_singleton] at hx; subst hx; exact wr ▸ hkn
  | notReceived _ _ ans | notRouted _ _ _ _ ans => simp [asRouted] at ans
  | drops | hands | cantReceive | cantRoute => simp at hx
  | tells _ err =>
    simp only [List.mem_singleton] at hx; subst hx
    obtain ⟨_, _, _, _, _, _, _, _, herr⟩ := err
    by_cases h4 : IsV4 k.octets
    · rw [ite_eq_left h4] at herr; exact fun hu => hu.1 (isV4_of_packet4 herr.2.2.2)
    · rw [ite_eq_right h4] at herr; obtain ⟨_, _, _, rfl⟩ := herr; exact no_udp_of_header6
  | replies _ _ rep =>
    simp only [List.mem_singleton] at hx; subst hx
    obtain ⟨_, _, _, _, hrep⟩ := rep
    by_cases h4 : IsV4 k.octets
    · rw [ite_eq_left h4] at hrep; exact fun hu => hu.1 (isV4_of_packet4 hrep.2.2.2.2)
    · rw [ite_eq_right h4] at hrep; obtain ⟨_, _, _, rfl⟩ := hrep; exact no_udp_of_header6
  | waits _ leaves better =>
    simp only [List.mem_cons, List.mem_map, Option.mem_toList] at hx
    rcases hx with rfl | ⟨o, ho, rfl⟩
    · unfold View.Leaves at leaves; split at leaves
      · exact fun hu => hkn (isUdpTo_of_hopLess leaves.2.choose_spec hu)
      · exact leaves ▸ hkn
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hred⟩ := better o ho
      by_cases h4 : IsV4 k.octets
      · rw [ite_eq_left h4] at hred; exact fun hu => hu.1 (isV4_of_packet4 hred.2.2)
      · rw [ite_eq_right h4] at hred; obtain ⟨_, _, _, _, rfl⟩ := hred; exact no_udp_of_header6
  | looks => simp only [List.mem_singleton] at hx; subst hx; exact hkn
  | sends => simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact hkn

theorem step_made_not_udp {dst : Octets} {v mid : View Unit} {k : Kept} {out : List Sent} {new : List Kept}
    (step : Step asRouted v k out new mid) (hkm : k.made = true → ¬ IsUdpTo dst k.octets) :
    ∀ x ∈ new, x.made = true → ¬ IsUdpTo dst x.octets := by
  intro x hx hxm
  cases step with
  | received _ shows ans wr =>
    simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at ans
    rw [← ans, shows.changed] at wr; simp only [List.mem_singleton] at hx; subst hx; exact wr ▸ hkm hxm
  | routed _ shows _ _ ans wr =>
    simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at ans
    rw [← ans.1, shows.changed] at wr; simp only [List.mem_singleton] at hx; subst hx; exact wr ▸ hkm hxm
  | notReceived _ _ ans | notRouted _ _ _ _ ans => simp [asRouted] at ans
  | drops | hands | cantReceive | cantRoute => simp at hx
  | tells _ err =>
    simp only [List.mem_singleton] at hx; subst hx
    obtain ⟨_, _, _, _, _, _, _, _, herr⟩ := err
    by_cases h4 : IsV4 k.octets
    · rw [ite_eq_left h4] at herr; exact fun hu => hu.1 (isV4_of_packet4 herr.2.2.2)
    · rw [ite_eq_right h4] at herr; obtain ⟨_, _, _, rfl⟩ := herr; exact no_udp_of_header6
  | replies _ _ rep =>
    simp only [List.mem_singleton] at hx; subst hx
    obtain ⟨_, _, _, _, hrep⟩ := rep
    by_cases h4 : IsV4 k.octets
    · rw [ite_eq_left h4] at hrep; exact fun hu => hu.1 (isV4_of_packet4 hrep.2.2.2.2)
    · rw [ite_eq_right h4] at hrep; obtain ⟨_, _, _, rfl⟩ := hrep; exact no_udp_of_header6
  | waits _ leaves better =>
    simp only [List.mem_cons, List.mem_map, Option.mem_toList] at hx
    rcases hx with rfl | ⟨o, ho, rfl⟩
    · unfold View.Leaves at leaves; split at leaves
      · exact fun hu => hkm hxm (isUdpTo_of_hopLess leaves.2.choose_spec hu)
      · exact leaves ▸ hkm hxm
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hred⟩ := better o ho
      by_cases h4 : IsV4 k.octets
      · rw [ite_eq_left h4] at hred; exact fun hu => hu.1 (isV4_of_packet4 hred.2.2)
      · rw [ite_eq_right h4] at hred; obtain ⟨_, _, _, _, rfl⟩ := hred; exact no_udp_of_header6
  | looks => simp only [List.mem_singleton] at hx; subst hx; exact hkm hxm
  | sends => simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact hkm hxm

theorem mixed6_has {v : View Unit} (ports : v.ports = (mixed6 random).map (·.map (·.2)))
    {p n : Nat} {a : Octets} (hhas : v.Has p a n) :
    n = 64 ∧ ((p = 0 ∧ a = own0) ∨ (p = 1 ∧ a = own1)) := by
  obtain ⟨set, at_, own, mem, rfl, rfl⟩ := hhas
  rw [View.At, ports] at at_
  rcases p with _ | _ | p
  · simp [mixed6] at at_; subst at_; simp [eth6] at mem; subst mem; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · simp [mixed6] at at_; subst at_; simp [bare6] at mem; subst mem; exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  · rw [List.getElem?_eq_none (by simp [mixed6])] at at_; cases at_

theorem mixed6_station_zero {v : View Unit} (ports : v.ports = (mixed6 random).map (·.map (·.2)))
    {p : Nat} {me : Octets} (link : v.Station p me) : p = 0 := by
  obtain ⟨set, at_, station, _⟩ := link
  rcases p with _ | _ | p
  · rfl
  · rw [View.At, ports] at at_; simp [mixed6, bare6] at at_; subst at_; simp at station
  · rw [View.At, ports, List.getElem?_eq_none (by simp [mixed6])] at at_; cases at_

theorem mixed6_way_peer0 {v : View Unit} (ports : v.ports = (mixed6 random).map (·.map (·.2)))
    (routes : v.routes = []) {src : Origin} {made : Bool} {hop : Hop}
    (way : v.Way src made peer0 hop) : ∃ ip, hop = .Port 0#usize ip ∧ octetsOf ip = peer0 := by
  cases way with
  | mine hmine =>
    obtain ⟨p, own, n, hhas, hsame | hany, _⟩ := hmine
    · obtain ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := mixed6_has random ports hhas <;> simp [own0, own1, peer0] at hsame
    · obtain ⟨hn, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := mixed6_has random ports hhas <;> (rw [hn] at hany; exact absurd hany.2.2.2 (by decide))
  | back _ hlink _ _ _ => exact absurd hlink (by unfold LinkLocal; decide)
  | near _ net _ _ _ out =>
    obtain ⟨own, hhas, hcov⟩ := net
    obtain ⟨hn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := mixed6_has random ports hhas
    · obtain ⟨q, ip, rfl, hq, hip⟩ := out
      have hq0 : q = 0#usize := UScalar.eq_of_val_eq hq
      subst hq0; exact ⟨ip, rfl, hip⟩
    · rw [hn] at hcov; exact absurd hcov.2 (by decide)
  | route _ best | toItself _ best | broadcast _ best | groupRoute _ best => simp [View.Longest, View.Leads, routes] at best
  | group _ hgrp =>
    rcases hgrp with hg | ⟨_, _, hhas, hbc⟩
    · exact absurd hg (by unfold Group; decide)
    · simp [BroadcastOf, peer0] at hbc

theorem eth_carries_not_udp_to_peer1 {f p : Octets} {v : View Unit}
    (hcar : Link.Eth.carried (spec f) = some (0x86dd, (spec f).drop 14))
    (hnot17 : byte (f.drop 14) 6 ≠ 17) (hc : v.Carries (eth6 random) f p) : ¬ IsUdpTo peer1 p := by
  obtain ⟨_, ⟨data, eth, hpre⟩, _⟩ := hc
  unfold EthCarries at eth; rw [hcar] at eth
  simp only [Option.some.injEq, Prod.mk.injEq] at eth
  have hdata : data = f.drop 14 := by
    have hmap := eth.2; unfold spec at hmap; rw [← List.map_drop] at hmap
    exact List.map_injective_iff.2 (fun a b h => by cases a; cases b; cases h; rfl) hmap.symm
  subst hdata; intro hu
  exact hnot17 ((byte_prefix hpre (by have := hu.2.1; omega)).symm.trans hu.2.2.1)

theorem bare_pkt6_not_udp_to_peer1 {p : Octets} {v : View Unit}
    (hc : v.Carries (bare6 random) pkt6 p) : ¬ IsUdpTo peer1 p := by
  obtain ⟨_, hpre⟩ := hc
  intro hu
  have h29 := byte_prefix hpre (by have := hu.2.1; omega : 29 < p.length)
  have hdst := congrArg (fun l => byte l 5) hu.2.2.2
  have hb : byte (part p 24 16) 5 = byte p 29 := by
    simp [byte, part, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide : 5 < 16), List.getElem?_drop]
  rw [hb, h29] at hdst; exact absurd hdst (by decide)

/-- Poll 1 invariant: tracks whether `f0` has been read and ensures `own0` failed once `f0` is read. -/
private theorem allowsAll_of_prefix {v : View Unit} {pre full : List (Call Unit Unit × Seen)}
    (hpre : pre <+: full) (hall : AllowsAll asRouted v full) : AllowsAll asRouted v pre := by
  induction pre generalizing v full with
  | nil => exact .none v
  | cons x xs ih =>
    obtain ⟨tail, htail⟩ := hpre
    rw [← htail] at hall
    cases hall with
    | next one more => exact .next one (ih ⟨tail, rfl⟩ more)

/-- Any `Runs` trace of `replay ports routes script` from index `at_` is a prefix of `script.drop at_`. -/
private theorem replay_runs_prefix {ports : List (NewPort Unit)} {routes : List RouteBy}
    {script : List (Call Unit Unit × Seen)} :
    ∀ {at_ last : Nat} {run : List (Call Unit Unit × Seen)},
      Runs (replay ports routes script) at_ run last → run <+: script.drop at_
  | _, _, _, .none _ => List.nil_prefix
  | s, _, _, .next does rest => by
    obtain ⟨hget, rfl⟩ := does
    have ih := replay_runs_prefix rest
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    rw [List.drop_eq_getElem_cons hlt]
    have heq : script[s]'hlt = _ :=
      Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
    rw [heq]
    exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩

private theorem waitsAfterOtherMacNa_poll4_send (v4a : View Unit)
    (hv4a_ports : v4a.ports = (mixed6 random).map (·.map (·.2)))
    (hv4a_routes : v4a.routes = [])
    (hv4a_held : v4a.held = [⟨.Port 1#usize, false, zero, passed6Body,
      .waits peer0 (.Port 0#usize (addr6 0#u8 9#u8)) (.Port 0#usize (addr6 0#u8 9#u8)) 0 true, False⟩])
    (hv4a_heard : (0, naPeer0) ∈ v4a.heard)
    (hv4a_lookups : v4a.lookups = [⟨(0, peer0), 0, 3⟩]) :
    ∃ v4b, Move asRouted v4a [.frame 0 passed6Eth] v4b ∧ v4b.held = [] ∧ v4b.lookups = [] := by
  let hop0 : Hop := .Port 0#usize (addr6 0#u8 9#u8)
  let kWait0 : Kept := ⟨.Port 1#usize, false, zero, passed6Body, .waits peer0 hop0 hop0 0 true, False⟩
  have hway0 : v4a.Way (.Port 1#usize) false peer0 hop0 := by
    refine .near (p := 0) (n := 64) ⟨by decide, by decide, ?_⟩
      ⟨own0, ⟨_, by rw [View.At, hv4a_ports]; rfl, _, List.mem_cons_self, rfl, rfl⟩, by decide⟩
      (fun _ _ ⟨_, hhas, _⟩ => (mixed6_has random hv4a_ports hhas).1.le) (by simp [View.Leads, hv4a_routes])
      (fun ⟨_, _, _, _, hbc⟩ => by simp [BroadcastOf, peer0] at hbc)
      ⟨0#usize, addr6 0#u8 9#u8, rfl, rfl, by decide⟩
    rintro ⟨_, _, _, hhas, hsame | hany, _⟩
    · obtain ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := mixed6_has random hv4a_ports hhas <;> simp [own0, own1, peer0] at hsame
    · obtain ⟨hn, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := mixed6_has random hv4a_ports hhas <;> (rw [hn] at hany; exact absurd hany.2.2.2 (by decide))
  have hclaims : Claims naPeer0 peer0 peerMac0 := by
    let hdr := header6 0 32 255 peer0 allNodes6
    let icmp := [136#u8, 0#u8, 249#u8, 18#u8, 0x20#u8, 0#u8, 0#u8, 0#u8] ++ peer0 ++ [2#u8, 1#u8] ++ peerMac0
    refine .inr ⟨hdr, icmp, ⟨?_, by simp [hdr, header6, Wire.length_beBytes, peer0, allNodes6]⟩,
      by decide, by decide, .inr (by simp [icmp, part, peer0]), 2#u8, peer0, [], .inr rfl,
      by simp [icmp, List.append_assoc]⟩
    unfold EthCarries; rw [carried_naPeer0]
    have h14 : (spec (ether [0x33#u8, 0x33#u8, 0#u8, 0#u8, 0#u8, 1#u8] peerMac0 0x86dd)).length = 14 := by decide
    have hna_eq : naPeer0 = ether [0x33#u8, 0x33#u8, 0#u8, 0#u8, 0#u8, 1#u8] peerMac0 0x86dd ++ (hdr ++ icmp) := by
      simp [naPeer0, hdr, icmp, List.append_assoc]
    rw [hna_eq, show spec (ether [0x33#u8, 0x33#u8, 0#u8, 0#u8, 0#u8, 1#u8] peerMac0 0x86dd ++ (hdr ++ icmp)) =
      spec (ether [0x33#u8, 0x33#u8, 0#u8, 0#u8, 0#u8, 1#u8] peerMac0 0x86dd) ++ spec (hdr ++ icmp) from List.map_append ..,
      ← h14, List.drop_left]
  have hpeer : octetsOf (addr6 0#u8 9#u8) = peer0 := by decide +kernel
  have hv4a_at : v4a.At 0 (eth6 random) := by unfold View.At; rw [hv4a_ports]; rfl
  have hm4_2 : Move asRouted v4a [.frame 0 passed6Eth] _ :=
    Move.packet (v := v4a) (before := []) (others := []) (k := kWait0) (by rw [hv4a_held]; rfl)
      (.sends (p := 0#usize) (ip := addr6 0#u8 9#u8) (set := eth6 random) (mtu := 1486#usize) rfl
        hway0
        hv4a_at
        (by unfold fictionet_stack.device.DeviceCapabilities.ip_mtu; dsimp only [eth6]
            exact congrArg ok (UScalar.eq_of_val_eq (by simp [Library.usize_saturating_sub_val])))
        (.whole rfl (by simp [kWait0, passed6Body, peer0, peer1]))
        ⟨eth6 random, hv4a_at,
          .inr ⟨[2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8], peerMac0,
            ⟨rfl, _, rfl, rfl⟩,
            .inr (.inr (.inr ⟨naPeer0, hv4a_heard, hpeer.symm ▸ hclaims⟩)),
            by rw [ite_eq_right (by decide : ¬ IsV4 passed6Body),
                 show padding (14 + passed6Body.length) = [] by decide, List.append_nil]; rfl⟩⟩)
  refine ⟨_, hm4_2, rfl, ?_⟩
  dsimp only [View.went]
  rw [hv4a_lookups]
  simp [hpeer]

private theorem waitsAfterOtherMacNa_poll4 (v3 : View Unit)
    (hv3_ports : v3.ports = (mixed6 random).map (·.map (·.2)))
    (hv3_routes : v3.routes = [])
    (hv3_now : v3.now = ⟨2400000#u64⟩)
    (hv3_held : v3.held = [⟨.Port 1#usize, false, zero, passed6Body,
      .waits peer0 (.Port 0#usize (addr6 0#u8 9#u8)) (.Port 0#usize (addr6 0#u8 9#u8)) 0 true, False⟩])
    (hv3_lookups : v3.lookups = [⟨(0, peer0), 0, 3⟩]) :
    AllowsAll asRouted v3
      [(Call.poll (D := Unit) ⟨2900000#u64⟩, ⟨true, at_ [(0#usize, naPeer0)], at_ [(0#usize, passed6Eth)],
         none, false, fun _ => false, 0⟩)] := by
  let s4 : Seen := ⟨true, at_ [(0#usize, naPeer0)], at_ [(0#usize, passed6Eth)], none, false, fun _ => false, 0⟩
  let v4 : View Unit := v3.begin s4 (Call.poll (D := Unit) ⟨2900000#u64⟩)
  have hv4_at : v3.at ⟨2900000#u64⟩ = { v3 with now := ⟨2900000#u64⟩ } := by
    unfold View.at; rw [hv3_now]; simp
  have hv4_eq : v4 = { v3 with now := ⟨2900000#u64⟩, coming := s4.came, written := none } := by
    simp only [v4, View.begin, hv4_at]
  have hv4_ports : v4.ports = (mixed6 random).map (·.map (·.2)) := by rw [hv4_eq]; exact hv3_ports
  have hv4_routes : v4.routes = [] := by rw [hv4_eq]; exact hv3_routes
  have hv4_held : v4.held = [⟨.Port 1#usize, false, zero, passed6Body,
      .waits peer0 (.Port 0#usize (addr6 0#u8 9#u8)) (.Port 0#usize (addr6 0#u8 9#u8)) 0 true, False⟩] := by
    rw [hv4_eq]; exact hv3_held
  have hv4_lookups : v4.lookups = [⟨(0, peer0), 0, 3⟩] := by rw [hv4_eq]; exact hv3_lookups
  have ⟨v4a, hm4_1, hv4a_p, hv4a_r, hv4a_h, hv4a_hd, hv4a_l⟩ :
      ∃ v4a : View Unit, Move asRouted v4 [] v4a ∧
        v4a.ports = (mixed6 random).map (·.map (·.2)) ∧
        v4a.routes = [] ∧
        v4a.held = [⟨.Port 1#usize, false, zero, passed6Body,
          .waits peer0 (.Port 0#usize (addr6 0#u8 9#u8)) (.Port 0#usize (addr6 0#u8 9#u8)) 0 true, False⟩] ∧
        (0, naPeer0) ∈ v4a.heard ∧
        v4a.lookups = [⟨(0, peer0), 0, 3⟩] :=
    ⟨_, Move.reads (v := v4) (port := 0#usize) (f := naPeer0) (more := []) (set := eth6 random) (packet := none)
        (by rw [hv4_eq]; simp [s4, at_]) (by rw [View.At, hv4_ports]; rfl) (by simp),
      hv4_ports, hv4_routes, by simpa using hv4_held, List.mem_append_right _ List.mem_cons_self, hv4_lookups⟩
  obtain ⟨v4b, hm4_2, hheld4b, hlook4b⟩ := waitsAfterOtherMacNa_poll4_send random v4a
    hv4a_p hv4a_r hv4a_h hv4a_hd hv4a_l
  exact .next ⟨[.frame 0 passed6Eth], fun p => by by_cases h : p = 0 <;> simp [at_, framesBy, h], rfl,
    .next hm4_1 (.next hm4_2 (.none _)), by simp [hheld4b], by simp [hlook4b]⟩ (.none _)

private theorem waitsAfterOtherMacNa_polls234 (v1 : View Unit)
    (hv1_ports : v1.ports = (mixed6 random).map (·.map (·.2)))
    (hv1_routes : v1.routes = [])
    (hv1_now : v1.now = zero)
    (hv1_failed : v1.failed = [])
    (hv1_untested : (0, own0) ∈ v1.untested)
    (hv1_held : v1.held = [⟨.Port 1#usize, false, zero, passed6Body,
      .waits peer0 (.Port 0#usize (addr6 0#u8 9#u8)) (.Port 0#usize (addr6 0#u8 9#u8)) 0 true, False⟩])
    (hv1_lookups : v1.lookups = [⟨(0, peer0), 0, 3⟩]) :
    AllowsAll asRouted v1
      [later ⟨1500000#u64⟩ [(0#usize, probeFrame)], later ⟨2400000#u64⟩ [],
       (.poll ⟨2900000#u64⟩, ⟨true, at_ [(0#usize, naPeer0)], at_ [(0#usize, passed6Eth)],
         none, false, fun _ => false, 0⟩)] := by
  have hns0 : ∀ {v : View Unit} {nonce : Option Octets},
      v.ports = (mixed6 random).map (·.map (·.2)) → v.failed = [] →
      (0, own0, 1500, nonce) ∈ v.tested → v.ms < 2500 → v.NoSourceNow6 0 := by
    intro v nonce hp hf ht hlt
    have hpr : v.probed 0 own0 = true := by
      simp only [View.probed, hf, List.contains_nil, Bool.not_false, Bool.true_and, List.any_eq_true]
      exact ⟨(0, own0, 1500, nonce), ht, by simp [hlt]⟩
    refine ⟨⟨own0, by simp [View.own, hp, mixed6, eth6, addr6, octetsOf, own0], by decide, hpr⟩, fun own hmem _ => ?_⟩
    simp only [View.own, hp, mixed6, List.map_cons, List.getElem?_cons_zero, Option.map_some, eth6,
      List.map_nil, List.mem_singleton] at hmem
    subst hmem; exact .inr hpr
  -- Poll 2 (`1500 ms`): emit Duplicate Address Detection probe `probeFrame` on port 0
  let c2 : Call Unit Unit × Seen := later ⟨1500000#u64⟩ [(0#usize, probeFrame)]
  let v2 : View Unit := v1.begin c2.2 c2.1
  have hv2_at : v1.at ⟨1500000#u64⟩ = { v1 with now := ⟨1500000#u64⟩ } := by
    unfold View.at; rw [hv1_now]; simp [zero]
  have hv2_eq : v2 = { v1 with now := ⟨1500000#u64⟩, coming := c2.2.came, written := none } := by
    simp only [v2, c2, later, View.begin, hv2_at]
  have hv2_ports : v2.ports = (mixed6 random).map (·.map (·.2)) := by rw [hv2_eq]; exact hv1_ports
  have hv2_ms : v2.ms = 1500 := by simp [View.ms, msOf, hv2_eq]
  have hv2_untested : (0, own0) ∈ v2.untested := by rw [hv2_eq]; exact hv1_untested
  obtain ⟨beforeU, othersU, hu_split⟩ := List.append_of_mem hv2_untested
  have hstation0 : v2.Station 0 [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] :=
    ⟨eth6 random, by rw [View.At, hv2_ports]; rfl, rfl, _, rfl, rfl⟩
  have htest0 : v2.Test 0 [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] own0 probeFrame := by
    refine ⟨by simp [View.own, hv2_ports, mixed6, eth6, addr6, octetsOf, own0],
      [14#u8, 1#u8] ++ testNonce6, .inr ⟨testNonce6, by decide, rfl⟩, by decide, by decide,
      [0x33#u8, 0x33#u8, 0xff#u8, 0#u8, 0#u8, 1#u8],
      [135#u8, 0#u8, 53#u8, 216#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ own0 ++ [14#u8, 1#u8] ++ testNonce6,
      .inr (.inl ⟨by decide, by decide, by decide⟩),
      ⟨[53#u8, 216#u8], by decide, by decide,
        by unfold Holds; decide +kernel⟩,
      by decide⟩
  let v2' : View Unit := { v2 with
    untested := beforeU ++ othersU
    tested := v2.tested ++ [(0, own0, v2.ms, probeNonce probeFrame)] }
  have hm2 : Move asRouted v2 [.frame 0 probeFrame] v2' :=
    Move.tests hstation0 hu_split htest0
  have hv2'_ms : v2'.ms = 1500 := hv2_ms
  have hv2'_tested : (0, own0, 1500, probeNonce probeFrame) ∈ v2'.tested := by
    simp [v2', hv2_ms]
  have hv2'_ns : v2'.NoSourceNow6 0 := hns0 hv2_ports (by dsimp only [v2']; rw [hv2_eq]; exact hv1_failed)
    hv2'_tested (by rw [hv2'_ms]; decide)
  refine .next ⟨[.frame 0 probeFrame], fun p => by by_cases h : p = 0 <;> simp [at_, framesBy, h], rfl,
    .next hm2 (.none v2'), ?_, ?_⟩ ?_
  · intro k hk; dsimp only [v2'] at hk; rw [hv2_eq] at hk; dsimp only at hk; rw [hv1_held, List.mem_singleton] at hk; subst hk
    exact .inr (.inr ⟨⟨(0, peer0), 0, 3⟩, by dsimp only [v2']; rw [hv2_eq]; exact hv1_lookups ▸ List.mem_singleton_self _,
      ⟨_, _, _, _, rfl, by simp [neighbor, addr6, octetsOf, peer0]⟩,
      .inr ⟨by decide, hv2'_ns, by rw [hv2'_ms]; decide⟩⟩)
  · intro l hl; dsimp only [v2'] at hl; rw [hv2_eq] at hl; dsimp only at hl; rw [hv1_lookups, List.mem_singleton] at hl; subst hl
    exact .inr (.inr (.inl ⟨by decide, hv2'_ns, by rw [hv2'_ms]; decide⟩))
  -- Poll 3 (`2400 ms`): probe sent at `1500 ms` is still less than a second old (`2400 < 2500`)
  let c3 : Call Unit Unit × Seen := later ⟨2400000#u64⟩ []
  let v3 : View Unit := v2'.begin c3.2 c3.1
  have hv2'_now : v2'.now = ⟨1500000#u64⟩ := by dsimp only [v2']; rw [hv2_eq]
  have hv3_at : v2'.at ⟨2400000#u64⟩ = { v2' with now := ⟨2400000#u64⟩ } := by
    unfold View.at; rw [hv2'_now]; simp
  have hv3_eq : v3 = { v2' with now := ⟨2400000#u64⟩, coming := c3.2.came, written := none } := by
    simp only [v3, c3, later, View.begin, hv3_at]
  have hv3_ms : v3.ms = 2400 := by simp [View.ms, msOf, hv3_eq]
  have hv3_ns : v3.NoSourceNow6 0 := hns0 (by rw [hv3_eq]; exact hv2_ports)
    (by rw [hv3_eq]; dsimp only [v2']; rw [hv2_eq]; exact hv1_failed)
    (by rw [hv3_eq]; exact hv2'_tested) (by rw [hv3_ms]; decide)
  refine .next ⟨[], fun p => by simp [at_, framesBy], rfl, .none v3, ?_, ?_⟩ ?_
  · intro k hk; rw [hv3_eq] at hk; dsimp only [v2'] at hk; rw [hv2_eq] at hk; dsimp only at hk; rw [hv1_held, List.mem_singleton] at hk; subst hk
    exact .inr (.inr ⟨⟨(0, peer0), 0, 3⟩, by rw [hv3_eq]; dsimp only [v2']; rw [hv2_eq]; exact hv1_lookups ▸ List.mem_singleton_self _,
      ⟨_, _, _, _, rfl, by simp [neighbor, addr6, octetsOf, peer0]⟩,
      .inr ⟨by decide, hv3_ns, by rw [hv3_ms]; decide⟩⟩)
  · intro l hl; rw [hv3_eq] at hl; dsimp only [v2'] at hl; rw [hv2_eq] at hl; dsimp only at hl; rw [hv1_lookups, List.mem_singleton] at hl; subst hl
    exact .inr (.inr (.inl ⟨by decide, hv3_ns, by rw [hv3_ms]; decide⟩))
  exact waitsAfterOtherMacNa_poll4 random v3
    (by rw [hv3_eq]; exact hv2_ports)
    (by rw [hv3_eq]; dsimp only [v2']; rw [hv2_eq]; exact hv1_routes)
    (by rw [hv3_eq])
    (by rw [hv3_eq]; dsimp only [v2']; rw [hv2_eq]; exact hv1_held)
    (by rw [hv3_eq]; dsimp only [v2']; rw [hv2_eq]; exact hv1_lookups)

/-- **Containment allows the four-poll wait when the incoming Neighbor Advertisement targets another station's unicast
MAC and the router probes `own0` at `1500 ms`: no conflict counts there, so `v.probed 0 own0` and `NoSourceNow6 0`
hold at `1500 ms` and `2400 ms`.** -/
theorem waitsAfterOtherMacNa_allowed :
    AllowsAll asRouted (View.start (mixed6 random) [] ())
      [polled [(0#usize, otherMacNaFrame), (0#usize, ethPkt6To1), (1#usize, pkt6)] [(1#usize, passed6To1)],
       later ⟨1500000#u64⟩ [(0#usize, probeFrame)], later ⟨2400000#u64⟩ [],
       (.poll ⟨2900000#u64⟩, ⟨true, at_ [(0#usize, naPeer0)], at_ [(0#usize, passed6Eth)],
         none, false, fun _ => false, 0⟩)] := by
  let hop0 : Hop := .Port 0#usize (addr6 0#u8 9#u8)
  let hop1 : Hop := .Port 1#usize (addr6 1#u8 9#u8)
  have hway1 {v : View Unit} (hp : v.ports = (mixed6 random).map (·.map (·.2))) (hr : v.routes = [])
      {src : Origin} : v.Way src false peer1 hop1 := by
    refine .near (p := 1) (n := 64) ⟨by decide, by decide, ?_⟩
      ⟨own1, ⟨_, by rw [View.At, hp]; rfl, _, List.mem_cons_self, rfl, rfl⟩, by decide⟩
      (fun _ _ ⟨_, hhas, _⟩ => (mixed6_has random hp hhas).1.le) (by simp [View.Leads, hr])
      (fun ⟨_, _, _, _, hbc⟩ => by simp [BroadcastOf, peer1] at hbc)
      ⟨1#usize, addr6 1#u8 9#u8, rfl, rfl, by decide⟩
    rintro ⟨_, _, _, hhas, hsame | hany, _⟩
    · obtain ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := mixed6_has random hp hhas <;> simp [own0, own1, peer1] at hsame
    · obtain ⟨hn, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := mixed6_has random hp hhas <;> (rw [hn] at hany; exact absurd hany.2.2.2 (by decide))
  have hway0 {v : View Unit} (hp : v.ports = (mixed6 random).map (·.map (·.2))) (hr : v.routes = [])
      {src : Origin} : v.Way src false peer0 hop0 := by
    refine .near (p := 0) (n := 64) ⟨by decide, by decide, ?_⟩
      ⟨own0, ⟨_, by rw [View.At, hp]; rfl, _, List.mem_cons_self, rfl, rfl⟩, by decide⟩
      (fun _ _ ⟨_, hhas, _⟩ => (mixed6_has random hp hhas).1.le) (by simp [View.Leads, hr])
      (fun ⟨_, _, _, _, hbc⟩ => by simp [BroadcastOf, peer0] at hbc)
      ⟨0#usize, addr6 0#u8 9#u8, rfl, rfl, by decide⟩
    rintro ⟨_, _, _, hhas, hsame | hany, _⟩
    · obtain ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := mixed6_has random hp hhas <;> simp [own0, own1, peer0] at hsame
    · obtain ⟨hn, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := mixed6_has random hp hhas <;> (rw [hn] at hany; exact absurd hany.2.2.2 (by decide))
  have hsmall48 : (48 : Nat) ≤ Usize.max := by scalar_tac
  have hcar_to1 {v : View Unit} : v.Carries (eth6 random) ethPkt6To1 pkt6To1 := by
    unfold View.Carries; dsimp only [eth6]
    refine ⟨by rw [Whole, ite_eq_right (by decide)]; decide, ⟨pkt6To1, ?_, List.prefix_refl _⟩, fun h => absurd h (by decide)⟩
    unfold EthCarries; rw [carried_ethPkt6To1]
    have hdrop : (spec ethPkt6To1).drop 14 = spec pkt6To1 := by decide +kernel
    rw [hdrop, ite_eq_right (by decide : ¬ IsV4 pkt6To1)]
  have hcar_pkt6 {v : View Unit} : v.Carries (bare6 random) pkt6 pkt6 :=
    ⟨by rw [Whole, ite_eq_right (by decide)]; decide, List.prefix_refl _⟩
  have hleaves1 {v : View Unit} {k : Kept} (ho : k.octets = pkt6To1) (hm : k.made = false) (hs : k.source = .Port 0#usize) :
      v.Leaves k hop1 passed6To1 := by
    unfold View.Leaves; rw [ite_eq_left ⟨⟨hm, by simp [hs]⟩, by simp [hop1]⟩]
    refine ⟨fun h => absurd h (by rw [ho]; unfold LinkLocal; decide), peer1, ?_⟩
    rw [ho, show passed6To1 = pkt6To1.set 7 (Wire.byte (byte pkt6To1 7 - 1)) by decide]
    exact .v6 (by decide) (by decide) (by decide)
  have hleaves0 {v : View Unit} {k : Kept} (ho : k.octets = pkt6) (hm : k.made = false) (hs : k.source = .Port 1#usize) :
      v.Leaves k hop0 passed6Body := by
    unfold View.Leaves; rw [ite_eq_left ⟨⟨hm, by simp [hs]⟩, by simp [hop0]⟩]
    refine ⟨fun h => absurd h (by rw [ho]; unfold LinkLocal; decide), peer0, ?_⟩
    rw [ho, show passed6Body = pkt6.set 7 (Wire.byte (byte pkt6 7 - 1)) by decide]
    exact .v6 (by decide) (by decide) (by decide)
  -- Poll 1
  let c1 := polled [(0#usize, otherMacNaFrame), (0#usize, ethPkt6To1), (1#usize, pkt6)] [(1#usize, passed6To1)]
  let v0 := (View.start (mixed6 random) [] ()).begin c1.2 c1.1
  have hv0_p : v0.ports = (mixed6 random).map (·.map (·.2)) := by simp [v0, c1, polled, View.begin, View.at, View.start, zero]
  have hrf_other : ((v0.own 0).filter fun a => v0.underTest 0 a && v0.conflicts 0 otherMacNaFrame a).map (0, ·) = [] := by
    have hown : v0.own 0 = [own0] := by simp [View.own, hv0_p, mixed6, eth6, addr6, octetsOf, own0]
    simp [hown, conflicts_otherMacNaFrame random hv0_p]
  have hm1_1 : Move asRouted v0 [] _ :=
    Move.reads (port := 0#usize) (f := otherMacNaFrame) (more := [ethPkt6To1]) (set := eth6 random) (packet := none)
      (by simp [v0, c1, polled, View.begin, at_]) (by rw [View.At, hv0_p]; rfl) (by simp)
  set v0a := { v0 with
    coming := Function.update v0.coming 0 [ethPkt6To1]
    heard := v0.heard ++ [(0, otherMacNaFrame)]
    owed := v0.owed ++ [(0, otherMacNaFrame)]
    failed := v0.failed ++ ((v0.own 0).filter fun a => v0.underTest 0 a && v0.conflicts 0 otherMacNaFrame a).map (0, ·)
    held := v0.held ++ [] }
  have hv0a_fail : v0a.failed = [] := by
    simpa [v0a, hrf_other] using (by simp [v0, c1, polled, View.begin, View.at, View.start, zero] : v0.failed = [])
  have hv0a_p : v0a.ports = (mixed6 random).map (·.map (·.2)) := hv0_p
  have hm1_2 : Move asRouted v0a [] _ :=
    Move.reads (port := 0#usize) (f := ethPkt6To1) (more := []) (set := eth6 random) (packet := some pkt6To1)
      (by simp [v0a]) (by rw [View.At, hv0a_p]; rfl) (by simpa using hcar_to1)
  let kTo1 : Kept := ⟨.Port 0#usize, false, zero, pkt6To1, .came, False⟩
  set v0b : View Unit := { v0a with
    coming := Function.update v0a.coming 0 []
    heard := v0a.heard ++ [(0, ethPkt6To1)]
    owed := v0a.owed ++ [(0, ethPkt6To1)]
    failed := v0a.failed ++ ((v0a.own 0).filter fun a => v0a.underTest 0 a && v0a.conflicts 0 ethPkt6To1 a).map (0, ·)
    held := v0a.held ++ ([⟨.Port 0#usize, false, v0a.now, pkt6To1, .came, False⟩] : List Kept) }
  have hv0b_fail : v0b.failed = [] := by
    have hown : v0a.own 0 = [own0] := by simp [View.own, hv0a_p, mixed6, eth6, addr6, octetsOf, own0]
    simp [v0b, hv0a_fail, hown, conflicts_ethPkt6To1 random hv0a_p]
  have hv0b_held : v0b.held = [kTo1] := by
    have hnow0 : v0a.now = zero := by simp [v0a, v0, c1, polled, View.begin, View.at, View.start, zero]
    have hheld0 : v0a.held = [] := by simp [v0a, v0, c1, polled, View.begin, View.at, View.start, zero]
    simp [v0b, hnow0, hheld0, kTo1]
  have hm1_3 : Move asRouted v0b [] { v0b with held := [{ kTo1 with stage := .seen }] } :=
    Move.packet (before := []) (others := []) hv0b_held (received rfl (by simpa [kTo1, pkt6To1, peer0, peer1] using hsmall48))
  have hm1_4 : Move asRouted { v0b with held := [{ kTo1 with stage := .seen }] } []
      { v0b with held := [{ kTo1 with stage := .goes peer1 hop1 hop1 }] } :=
    Move.packet (before := []) (others := []) (k := { kTo1 with stage := .seen }) rfl
      (routed rfl (by simpa [kTo1, pkt6To1, peer0, peer1] using hsmall48)
        (by unfold View.Next; rw [ite_eq_right (fun h => absurd h.2 (by decide))]; decide)
        (hway1 (by simpa [v0b] using hv0a_p) (by simp [v0b, v0a, v0, c1, polled, View.begin, View.at, View.start, zero])))
  have hm1_5 : Move asRouted { v0b with held := [{ kTo1 with stage := .goes peer1 hop1 hop1 }] } []
      { v0b with held := [{ kTo1 with octets := passed6To1, stage := .waits peer1 hop1 hop1 0 false }] } :=
    Move.packet (before := []) (others := []) (k := { kTo1 with stage := .goes peer1 hop1 hop1 }) rfl
      (.waits (redirect := none) rfl (hleaves1 rfl rfl rfl) (by simp))
  set v0b' : View Unit := v0b.went (1, peer1)
  have hm1_6 : Move asRouted { v0b with held := [{ kTo1 with octets := passed6To1, stage := .waits peer1 hop1 hop1 0 false }] }
      [.frame 1 passed6To1] { v0b' with held := [] } :=
    Move.packet (v := { v0b with held := [{ kTo1 with octets := passed6To1, stage := .waits peer1 hop1 hop1 0 false }] })
      (before := []) (others := []) (k := { kTo1 with octets := passed6To1, stage := .waits peer1 hop1 hop1 0 false }) rfl
      (.sends (p := 1#usize) (ip := addr6 1#u8 9#u8) (set := bare6 random) (mtu := 1500#usize) rfl
        (hway1 (v := { v0b with held := [{ kTo1 with octets := passed6To1, stage := .waits peer1 hop1 hop1 0 false }] })
          (by simpa [v0b] using hv0a_p) (by simp [v0b, v0a, v0, c1, polled, View.begin, View.at, View.start, zero]))
        (by rw [View.At]; simp only [v0b, hv0a_p]; rfl) rfl
        (.whole rfl (by decide)) ⟨bare6 random, by rw [View.At]; simp only [v0b, hv0a_p]; rfl, .inl ⟨rfl, rfl⟩⟩)
  let kPkt6 : Kept := ⟨.Port 1#usize, false, zero, pkt6, .came, False⟩
  have hm1_7 : Move asRouted { v0b' with held := [] } [] _ :=
    Move.reads (port := 1#usize) (f := pkt6) (more := []) (set := bare6 random) (packet := some pkt6)
      (by simp [v0b', v0b, v0a, v0, c1, polled, View.begin, at_, View.went])
      (by rw [View.At]; simp only [v0b', View.went, v0b, hv0a_p]; rfl) (by simpa using hcar_pkt6)
  set v0c : View Unit := { v0b' with
    coming := Function.update v0b'.coming 1 []
    heard := v0b'.heard ++ [(1, pkt6)]
    owed := v0b'.owed ++ [(1, pkt6)]
    failed := v0b'.failed ++ []
    held := [] ++ [kPkt6] }
  have hm1_8 : Move asRouted v0c [] { v0c with held := [{ kPkt6 with stage := .seen }] } :=
    Move.packet (before := []) (others := []) rfl (received rfl (by simpa [kPkt6, pkt6, peer0, peer1] using hsmall48))
  have hm1_9 : Move asRouted { v0c with held := [{ kPkt6 with stage := .seen }] } []
      { v0c with held := [{ kPkt6 with stage := .goes peer0 hop0 hop0 }] } :=
    Move.packet (before := []) (others := []) (k := { kPkt6 with stage := .seen }) rfl
      (routed rfl (by simpa [kPkt6, pkt6, peer0, peer1] using hsmall48)
        (by unfold View.Next; rw [ite_eq_right (fun h => absurd h.2 (by decide))]; decide) (hway0 (by simpa [v0c, v0b', View.went] using hv0a_p) (by simp [v0c, v0b', View.went, v0b, v0a, v0, c1, polled, View.begin, View.at, View.start, zero])))
  have hm1_10 : Move asRouted { v0c with held := [{ kPkt6 with stage := .goes peer0 hop0 hop0 }] } []
      { v0c with held := [{ kPkt6 with octets := passed6Body, stage := .waits peer0 hop0 hop0 0 false }] } :=
    Move.packet (before := []) (others := []) (k := { kPkt6 with stage := .goes peer0 hop0 hop0 }) rfl
      (.waits (redirect := none) rfl (hleaves0 rfl rfl rfl) (by simp))
  let kWait0 : Kept := { kPkt6 with octets := passed6Body, stage := .waits peer0 hop0 hop0 0 true }
  have hm1_11 : Move asRouted { v0c with held := [{ kPkt6 with octets := passed6Body, stage := .waits peer0 hop0 hop0 0 false }] }
      [] { v0c with
        lookups := v0c.lookups ++ [⟨(0, peer0), v0c.ms, 3⟩]
        held := [kWait0] } :=
    Move.packet (before := []) (others := []) (k := { kPkt6 with octets := passed6Body, stage := .waits peer0 hop0 hop0 0 false }) rfl
      (.looks (a := (0, peer0)) rfl (by simp [hop0, neighbor, addr6, octetsOf, peer0])
        (.begins (by simp [v0c, v0b', View.went, v0b, v0a, v0, c1, polled, View.begin, View.at, View.start, zero])
          (by simp [Kept.Asked])))
  let v1 : View Unit := { v0c with lookups := v0c.lookups ++ [⟨(0, peer0), v0c.ms, 3⟩], held := [kWait0] }
  have hv1_ports : v1.ports = (mixed6 random).map (·.map (·.2)) := hv0a_p
  have hv1_routes : v1.routes = [] := by simp [v1, v0c, v0b', View.went, v0b, v0a, v0, c1, polled, View.begin, View.at, View.start, zero]
  have hv1_now : v1.now = zero := by simp [v1, v0c, v0b', View.went, v0b, v0a, v0, c1, polled, View.begin, View.at, View.start, zero]
  have hv1_ms : v1.ms = 0 := by simp [View.ms, msOf, hv1_now, zero]
  have hv1_failed : v1.failed = [] := by simpa [v1, v0c, v0b', View.went] using hv0b_fail
  have hv1_untested : (0, own0) ∈ v1.untested := by
    simp [v1, v0c, v0b', View.went, v0b, v0a, v0, c1, polled, View.begin, View.at, View.start, zero, mixed6, eth6, addr6, octetsOf, own0]
  have hv1_held : v1.held = [kWait0] := rfl
  have hv1_lookups : v1.lookups = [⟨(0, peer0), 0, 3⟩] := by
    have hl0 : v0c.lookups = [] := by simp [v0c, v0b', View.went, v0b, v0a, v0, c1, polled, View.begin, View.at, View.start, zero]
    have hm0 : v0c.ms = 0 := hv1_ms
    simp [v1, hl0, hm0]
  have hmoves1 : Moves asRouted v0 [.frame 1 passed6To1] v1 :=
    .next hm1_1 (.next hm1_2 (.next hm1_3 (.next hm1_4 (.next hm1_5 (.next hm1_6
      (.next hm1_7 (.next hm1_8 (.next hm1_9 (.next hm1_10 (.next hm1_11 (.none _)))))))))))
  refine .next ⟨[.frame 1 passed6To1], fun p => by by_cases h : p = 1 <;> simp [at_, framesBy, h], rfl,
    hmoves1, ?_, ?_⟩ ?_
  · intro k hk
    rw [hv1_held, List.mem_singleton] at hk; subst hk
    refine .inr (.inl ?_)
    simp [hv1_ms, kWait0, kPkt6, msOf, zero]
  · intro l hl
    rw [hv1_lookups, List.mem_singleton] at hl; subst hl
    exact .inr (.inl (by simp [hv1_ms]))
  exact waitsAfterOtherMacNa_polls234 random v1 hv1_ports hv1_routes hv1_now hv1_failed
    hv1_untested hv1_held hv1_lookups

theorem waitsAfterOtherMacNa_contained : Contained asRouted (waitsAfterOtherMacNa random) := by
  intro ports routes program made last steps run hmade hruns
  cases program
  obtain ⟨rfl, rfl, hmade0⟩ := hmade
  obtain rfl := Option.some.inj hmade0
  exact allowsAll_of_prefix (by simpa using replay_runs_prefix hruns) (waitsAfterOtherMacNa_allowed random)

end RouterAccept.Planted