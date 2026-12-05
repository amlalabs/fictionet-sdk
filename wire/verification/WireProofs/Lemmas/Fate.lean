module

public import WireProofs.Lemmas.Basics

@[expose] public section

/-! # What happens to a packet the network takes

Theorems about the Aeneas translation of `Network::fate` in
`network/src/lib.rs`. `fate` answers the spec's `fate` for the packet the
model takes next: the same drop reason, or the same row with its port and
due time, on a link with room.

The facts about the spec these theorems and `arrive` use live in
`NetReach`, which imports no translation.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel
open fictionet_codec.machine

namespace NetTake

/-- Port `t` has a link with room for one more row. -/
def Room (c : NetworkSpec.Config) (s : NetworkSpec.State) (t : Nat) : Prop :=
  ∃ link, c.links[t]? = some link ∧ NetworkSpec.occupancy s t < link.holds

/-- A translated fate is the spec's fate of packet `p`: the same drop
reason, or the same row with its port and due time. A kept row's port has
room. -/
def FateIs (c : NetworkSpec.Config) (s : NetworkSpec.State) (p : NetworkSpec.Packet) :
    fictionet_network.Fate → Prop
  | .Drop reason => NetworkSpec.fate s p = .drop (reasonOf reason)
  | .Due target due =>
    NetworkSpec.fate s p = .keep ⟨p, target.val, due.val⟩ ∧ Room c s target.val

/-- `fate` answers the spec's fate of the packet the model takes next. -/
theorem fate_spec (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State)
    (inv : Inv c m s) (r : NetReach.Reach c s) (source : Usize) (bytes : Slice U8) :
    fictionet_network.Network.fate mem m source bytes ⦃ f =>
      FateIs c s (arriving s source.val (NetHeader.specBytes bytes.val)) f ⦄ := by
  unfold fictionet_network.Network.fate
  have hcfg : s.config = c := (NetReach.good r).config
  subst hcfg
  have hC := inv.config
  have hnow := inv.now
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
      have hr : NetworkSpec.route s.config.routes (NetHeader.specAddress wanted) =
          some target.val := ho1.symm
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
          have hlen := inv.lanes_len
          simp only [mem_lanes_ref, asRef_ok, bind_ok]
          step as ⟨l, hl⟩
          have hcount : l.scheduled.val = NetworkSpec.occupancy s target.val := by
            rw [hl]; exact (inv.lanes target.val (by omega)).count
          split
          · rename_i hle
            simp only [spec_ok]
            exact fate_full s p _ _ _ _ hd hr hn hf (by
              show far.holds.val ≤ _; rw [← hcount]; scalar_tac)
          · rename_i hlt
            have hroom : NetworkSpec.occupancy s target.val < (specLink far).holds := by
              show _ < far.holds.val; rw [← hcount]; scalar_tac
            have hnb : tval m.now ≤ U64.max := by unfold tval; scalar_tac
            step as ⟨i1, hi1⟩
            have h1 : i1.val = tval m.now := by rw [hi1]; exact U64.cast_U128_val_eq _
            step as ⟨i2, hi2⟩
            have h2 : i2.val = near.delay.val := by rw [hi2]; exact U64.cast_U128_val_eq _
            step as ⟨i3, hi3⟩
            step as ⟨i4, hi4⟩
            have h4 : i4.val = far.delay.val := by rw [hi4]; exact U64.cast_U128_val_eq _
            step as ⟨due, hdue⟩
            refine ⟨?_, ⟨specLink far, hf, hroom⟩⟩
            rw [fate_room s p _ _ _ _ hd hr hn hf hroom, hdue, hi3, h1, h2, h4, hpa, hnow]
            rfl

#print axioms fate_spec

end NetTake
