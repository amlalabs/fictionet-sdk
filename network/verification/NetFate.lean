module

public import NetBasics

@[expose] public section

/-! # What happens to a packet the network takes

Theorems about the Aeneas translation of `Network::room` and
`Network::fate` in `network/src/lib.rs`, one per translated function. `fate`
answers the spec's `fate` for the packet the model takes next: the same drop
reason, or the same row with its port and due time, or the same row held by
a window, with the pair's key and the next start or stop of its windows.

The facts about the spec these theorems and `arrive` use live in
`NetReach`, which imports no translation.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetTimeFacts NetTimeline NetTimelineBuild NetHeap NetRanked
open NetModel

namespace NetTake

/-! ## The spec's `fate`, case by case -/


/-! ## `room` and `fate` -/

/-- Port `t` has a link with room for one more row. -/
def Room (c : NetworkSpec.Config) (s : NetworkSpec.State) (t : Nat) : Prop :=
  ∃ link, c.links[t]? = some link ∧ NetworkSpec.occupancy s t < link.holds

/-- A translated fate is the spec's fate of packet `p` from `source`: the
same drop reason; or the same row with its port and due time; or the same
row held by a window, with the key of the pair between the two ports and the
next start or stop of the pair's windows. A kept row's port has room. -/
def FateIs (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (s : NetworkSpec.State)
    (source : Nat) (p : NetworkSpec.Packet) : fictionet_network.Fate → Prop
  | .Drop reason => NetworkSpec.fate s p = .drop (reasonOf reason)
  | .Due target due =>
    (∃ base, NetworkSpec.fate s p = .keep ⟨p, target.val, base, some due.val⟩) ∧
      Room c s target.val
  | .Held target base pair «until» =>
    NetworkSpec.fate s p = .keep ⟨p, target.val, base.val, none⟩ ∧ Room c s target.val ∧
      ∃ k ∈ m.config.windows.keys.val, k.from.val = source ∧ k.to = target ∧ k.pair = pair ∧
        «until».map tval = nextBoundary (pairOf c.windows source target.val) s.now

/-- `room` drops the packet as `Full` when the link to `target` holds all
it can, and leaves the fate alone otherwise. -/
theorem room_spec (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (s : NetworkSpec.State)
    (inv : Inv c m s) (target : Usize) (far : fictionet_network.setup.Link) (fate : fictionet_network.Fate)
    (ht : target.val < c.links.length) :
    fictionet_network.Network.room m target far fate ⦃ r =>
      (far.holds.val ≤ NetworkSpec.occupancy s target.val → r = .Drop .Full) ∧
      (NetworkSpec.occupancy s target.val < far.holds.val → r = fate) ⦄ := by
  unfold fictionet_network.Network.room
  have hlen := inv.lanes_len
  -- A `usize` is no wider than a `u64`, so the cast keeps the value.
  have hfit : far.holds.val ≤ UScalar.max .U64 := by
    have h := far.holds.hmax
    have hbits : UScalarTy.Usize.numBits ≤ 64 := by
      simp only [UScalarTy.numBits]
      cases System.Platform.numBits_eq <;> simp_all
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) hbits
    simp only [UScalar.max, UScalarTy.numBits]
    omega
  step with UScalar.cast_inBounds_spec .U64 far.holds hfit as ⟨wide, hwide⟩
  step as ⟨l, hl⟩
  have hheld : l.held.val = NetworkSpec.occupancy s target.val := by
    rw [hl]; exact (inv.lanes target.val (by omega)).held
  split
  · rename_i hle
    simp only [spec_ok]
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · trivial
    · exfalso; scalar_tac
  · rename_i hlt
    simp only [spec_ok]
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · exfalso; scalar_tac
    · trivial

/-- `fate` answers the spec's fate of the packet the model takes next. -/
theorem fate_spec (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (s : NetworkSpec.State)
    (inv : Inv c m s) (r : NetReach.Reach c s) (source : Usize) (bytes : Slice U8) :
    fictionet_network.Network.fate m source bytes ⦃ f =>
      FateIs c m s source.val (arriving s source.val (NetHeader.specBytes bytes.val)) f ⦄ := by
  unfold fictionet_network.Network.fate
  have hcfg : s.config = c := (NetReach.good r).config
  subst hcfg
  have hC := inv.config
  have hnow := inv.now
  -- The packet the model takes: its bytes and source are the call's.
  generalize hp : arriving s source.val (NetHeader.specBytes bytes.val) = p
  have hpb : p.bytes = NetHeader.specBytes bytes.val := by rw [← hp]; rfl
  have hps : p.source = source.val := by rw [← hp]; rfl
  have hpa : p.accepted = s.now := by rw [← hp]; rfl
  step with NetHeader.destination_spec bytes as ⟨o, ho⟩
  rw [← hpb] at ho
  cases o with
  | none =>
    simp only [spec_ok]
    exact fate_malformed s p ho.symm
  | some wanted =>
    simp only
    have hd : NetworkSpec.destination p.bytes = some (NetHeader.specAddress wanted) := ho.symm
    step with config_port_for_spec m.config s.config hC wanted as ⟨o1, ho1⟩
    cases o1 with
    | none =>
      simp only [spec_ok]
      exact fate_unrouted s p _ hd ho1.symm
    | some target =>
      simp only
      have hr : NetworkSpec.route s.config.routes (NetHeader.specAddress wanted) = some target.val :=
        ho1.symm
      step with link_spec m.config s.config hC source as ⟨o2, ho2⟩
      rw [← hps] at ho2
      cases o2 with
      | none =>
        simp only [spec_ok]
        exact fate_no_near s p _ _ hd hr ho2.symm
      | some near =>
        simp only
        have hn : s.config.links[p.source]? = some (specLink near) := ho2.symm
        step with link_spec m.config s.config hC target as ⟨o3, ho3⟩
        cases o3 with
        | none =>
          simp only [spec_ok]
          exact fate_no_far s p _ _ hd hr ho3.symm
        | some far =>
          simp only
          have hf : s.config.links[target.val]? = some (specLink far) := ho3.symm
          have ht : target.val < s.config.links.length := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hf
            cases hf
          have hnb : tval m.now ≤ U64.max := by unfold tval; scalar_tac
          step as ⟨i1, hi1⟩
          have h1 : i1.val = tval m.now := by rw [hi1]; exact U64.cast_U128_val_eq _
          step as ⟨i2, hi2⟩
          have h2 : i2.val = near.delay.val := by rw [hi2]; exact U64.cast_U128_val_eq _
          step as ⟨i3, hi3⟩
          step as ⟨i4, hi4⟩
          have h4 : i4.val = far.delay.val := by rw [hi4]; exact U64.cast_U128_val_eq _
          step as ⟨base, hbase⟩
          have hbv : base.val = p.accepted + (specLink near).delay + (specLink far).delay := by
            rw [hbase, hi3, h1, h2, h4, hpa, hnow]; rfl
          -- What `room` leaves of a fate that keeps the packet.
          have kept : ∀ (keep : fictionet_network.Fate),
              (NetworkSpec.condition s.config s.now p.source target.val ≠ .drop) →
              (NetworkSpec.occupancy s target.val < far.holds.val → FateIs s.config m s source.val p keep) →
              fictionet_network.Network.room m target far keep ⦃ f => FateIs s.config m s source.val p f ⦄ := by
            intro keep hcond hkeep
            apply WP.spec_mono (room_spec s.config m s inv target far keep ht)
            intro f ⟨hfull, hroom⟩
            by_cases hle : far.holds.val ≤ NetworkSpec.occupancy s target.val
            · rw [hfull hle]
              exact fate_full s p _ _ _ _ hd hr hn hf hcond hle
            · rw [hroom (by omega)]
              exact hkeep (by omega)
          have hrm : NetworkSpec.occupancy s target.val < far.holds.val → Room s.config s target.val :=
            fun h => ⟨specLink far, hf, h⟩
          step with config_pair_spec m.config s.config hC source target as ⟨o4, hsome, hnone⟩
          cases o4 with
          | none =>
            simp only
            have hcond : NetworkSpec.condition s.config s.now p.source target.val = .open 0 := by
              rw [condition_pair, hps, hnone rfl]; rfl
            apply kept _ (by rw [hcond]; simp)
            intro hroom
            refine ⟨⟨p.accepted + (specLink near).delay + (specLink far).delay, ?_⟩, hrm hroom⟩
            rw [fate_open s p _ _ _ _ 0 hd hr hn hf hcond hroom, hbv]
            rfl
          | some pair =>
            simp only
            obtain ⟨k, hk, hkf, hkt, hkp⟩ := hsome pair rfl
            subst hkp
            step with config_phase m.config s.config hC k hk m.now as ⟨phase, heff, huntil⟩
            rw [hnow, hkf, hkt] at heff huntil
            rw [← hps] at heff
            cases hph : phase.effect with
            | «Open» extra =>
              rw [hph] at heff
              simp only
              step as ⟨i5, hi5⟩
              have h5 : i5.val = extra.val := by rw [hi5]; exact U64.cast_U128_val_eq _
              step as ⟨i6, hi6⟩
              have hcond : NetworkSpec.condition s.config s.now p.source target.val = .open extra.val :=
                heff.symm
              apply kept _ (by rw [hcond]; simp)
              intro hroom
              refine ⟨⟨p.accepted + (specLink near).delay + (specLink far).delay, ?_⟩, hrm hroom⟩
              rw [fate_open s p _ _ _ _ extra.val hd hr hn hf hcond hroom, hi6, hbv, h5]
            | Drop =>
              rw [hph] at heff
              simp only [spec_ok]
              exact fate_condition s p _ _ _ _ hd hr hn hf heff.symm
            | Hold =>
              rw [hph] at heff
              simp only
              have hcond : NetworkSpec.condition s.config s.now p.source target.val = .hold := heff.symm
              apply kept _ (by rw [hcond]; simp)
              intro hroom
              refine ⟨?_, hrm hroom, k, hk, by rw [hkf], hkt, rfl, huntil⟩
              rw [fate_hold s p _ _ _ _ hd hr hn hf hcond hroom, hbv]

#print axioms room_spec
#print axioms fate_spec

end NetTake
