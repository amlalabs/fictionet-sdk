module

import Millis
public import WireProofs.Effect.Network.Accessors
public import WireProofs.Effect.Header.Destination
public import WireProofs.Lemmas.Reach
import all FictionetWire.Groups.Network_fate

@[expose] public section

/-! # Effect lemma for `Network::fate`

`fate_spec` states the effect of `Network::fate` in `network/src/lib.rs`: it
answers the spec's `fate` for the arriving packet, and any kept row's target
link has room.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel

namespace NetTake

/-- Port `t` has a link with a row left for one more packet. -/
def Room (m : Net) (t : Nat) : Prop :=
  ∃ ht : t < m.links.val.length, m.links.val[t].scheduled.val < m.links.val[t].rows.val.length

/-- A translated fate is the spec's fate of packet `p`: the same drop
reason, or the same row with its port and due time. A kept row's port has
room. -/
def FateIs (m : Net) (s : NetworkSpec.State) (p : NetworkSpec.Packet) :
    fictionet_wire.Fate → Prop
  | .Drop reason => NetworkSpec.fate s p = .drop (reasonOf reason)
  | .Due target due => NetworkSpec.fate s p = .keep ⟨p, target.val, due.val⟩ ∧ Room m target.val

/-- `fate` answers the spec's fate of the packet the model takes next. -/
theorem fate_spec (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State)
    (inv : Inv c m s) (r : NetReach.Reach c s) (source : Usize) (bytes : Slice U8)
    (attached : source.val < c.links.length) :
    fictionet_wire.Network.fate mem m source bytes ⦃ f =>
      FateIs m s (arriving s source.val (NetHeader.specBytes bytes.val)) f ⦄ := by
  unfold fictionet_wire.Network.fate
  have hcfg : s.config = c := (NetReach.good r).config
  subst hcfg
  have hnow := inv.now
  have hlen := inv.links_len
  have link_at : ∀ (t : Nat) (ht : t < m.links.val.length),
      s.config.links[t]? = some (specLink m.links.val[t]) := fun t ht => by
    simp [← inv.config.stands.links, ht]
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
    step with NetBasics.port_for_spec inv.config wanted as ⟨o1, ho1⟩
    cases o1 with
    | none =>
      simp only [spec_ok]
      exact fate_unrouted s p _ hd ho1.symm
    | some target =>
      simp only [NetBasics.links_eq, bind_ok]
      have hr : NetworkSpec.route s.config.routes (NetHeader.specAddress wanted) =
          some target.val := ho1.symm
      obtain ⟨route, hroute, hport⟩ := NetworkSpec.route_mem hr
      have ht : target.val < m.links.val.length := by
        rw [hlen, ← hport]; exact inv.config.ports route hroute
      step as ⟨near, hnear⟩
      step as ⟨far, hfar⟩
      have hn : s.config.links[p.source]? = some (specLink near) := by
        rw [hps, link_at _ (by omega), hnear]
      have hf : s.config.links[target.val]? = some (specLink far) := by rw [link_at _ ht, hfar]
      have hcount : far.scheduled.val = NetworkSpec.occupancy s target.val := by
        rw [hfar]; exact (inv.links target.val ht).count
      simp only [mem_rows_ref, asRef_ok, Machines.as_micros_eq, bind_ok]
      split
      · rename_i hle
        simp only [spec_ok]
        exact fate_full s p _ _ _ _ hd hr hn hf (by
          show far.rows.val.length ≤ _; rw [← hcount]; scalar_tac)
      · rename_i hlt
        have hroom : far.scheduled.val < far.rows.val.length := by scalar_tac
        have hnb : tval m.now ≤ U64.max := by unfold tval; scalar_tac
        step as ⟨i1, hi1⟩
        have h1 : i1.val = tval m.now := by rw [hi1]; exact U64.cast_U128_val_eq _
        step as ⟨i2, hi2⟩
        have h2 : i2.val = near.delay.val := by rw [hi2]; exact U64.cast_U128_val_eq _
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        have h4 : i4.val = far.delay.val := by rw [hi4]; exact U64.cast_U128_val_eq _
        step as ⟨due, hdue⟩
        refine ⟨?_, ht, by rw [← hfar]; exact hroom⟩
        rw [fate_room s p _ _ _ _ hd hr hn hf (by rw [← hcount]; exact hroom), hdue, hi3, h1, h2,
          h4, hpa, hnow]
        rfl

end NetTake
