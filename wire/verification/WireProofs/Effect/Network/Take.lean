module

public import WireProofs.Effect.Network.Arrive
import all FictionetNetwork.Groups.Network_take_loop_body

@[expose] public section

/-! # Effect lemmas for `Network::take` and `Network::take_loop`

Defines the named postcondition `Taken` and proves `take_loop_spec` and
`take_spec` for `network/src/lib.rs`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel

namespace NetTake

/-- What `take` leaves, for a machine `m` that stood for `s`: the machine
stands for the model's state after `take`, which a run reaches; the packets
left with the host are the ones the model refuses; the notes gained are the
model's; the configuration and the current port are unchanged. -/
structure Taken (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State)
    (inputs : List Packet) (notes : List (fictionet_network.Dropped Packet))
    (m' : Net) (rest : List Packet) (notes' : List (fictionet_network.Dropped Packet)) : Prop where
  inv : Inv c m' (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).1
  reach : NetReach.Reach c (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).1
  refused_eq : rest.map bytesOf = (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).2.2
  notes_eq : ∃ ds, notes' = notes ++ ds ∧
    ds.map noteOf = (NetworkSpec.take s m.«at».val (inputs.map bytesOf) []).2.1.map shown
  config_eq : m'.config = m.config
  at_eq : m'.«at» = m.«at»

/-- The machine, the packets left and the notes the loop of `take` answers
with, unpacked without deep numeric projections. -/
def built (x : NetSetup.Config × Slice Lane × NetRanked.Rk × Usize × Time × U64 × U64 × U64 ×
    fictionet_network.Counts × List Packet × List (fictionet_network.Dropped Packet)) :
    Net × List Packet × List (fictionet_network.Dropped Packet) :=
  let (cfg, lanes, firsts, r1) := x
  let (at_, now, held, r2) := r1
  let (taken, delivered, drops, r3) := r2
  let (rest, notes) := r3
  (fictionet_network.Network.mk cfg lanes firsts at_ now held taken delivered drops, rest, notes)

theorem take_loop_unfold (m : Net) (inputs : List Packet)
    (notes : List (fictionet_network.Dropped Packet)) :
    fictionet_network.Network.take_loop mem listSource collect m inputs notes =
      Std.bind (fictionet_network.Network.take_loop.body mem listSource collect m inputs notes)
        (fun r => match r with
          | cont x => fictionet_network.Network.take_loop mem listSource collect x.1 x.2.1 x.2.2
          | done x => ok x) := by
  unfold fictionet_network.Network.take_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b, c⟩ | x <;> rfl

/-- The loop of `take`, by induction on the packets left to take (the
measure is their number): each is taken by `arrive` while `taken` can count
it, and the rest stay with the host. -/
theorem take_loop_spec (c : NetworkSpec.Config) :
    ∀ (inputs : List Packet) (m : Net) (s : NetworkSpec.State), Inv c m s →
      NetReach.Reach c s → ∀ (notes : List (fictionet_network.Dropped Packet)), m.«at».val < c.links.length →
      fictionet_network.Network.take_loop mem listSource collect m inputs notes ⦃ x =>
        let res := built x
        Taken c m s inputs notes res.1 res.2.1 res.2.2 ⦄ := by
  intro inputs
  induction inputs with
  | nil =>
    intro m s inv r notes attached
    rw [take_loop_unfold]
    simp only [fictionet_network.Network.take_loop.body, listSource]
    split
    · simp only [bind_ok, uncurry_apply_pair, spec_ok, built]
      exact
        { inv := inv
          reach := r
          refused_eq := rfl
          notes_eq := ⟨[], (List.append_nil _).symm, rfl⟩
          config_eq := rfl
          at_eq := rfl }
    · simp only [bind_ok, spec_ok, built]
      exact
        { inv := inv
          reach := r
          refused_eq := rfl
          notes_eq := ⟨[], (List.append_nil _).symm, rfl⟩
          config_eq := rfl
          at_eq := rfl }
  | cons p ps ih =>
    intro m s inv r notes attached
    have htaken := inv.taken
    have hmax : core.num.U64.MAX.val = 2 ^ 64 - 1 := by
      simp [core.num.U64.MAX, U64.rMax]
    rw [take_loop_unfold]
    simp only [fictionet_network.Network.take_loop.body, listSource]
    split
    · rename_i hlt
      have room : s.taken + 1 < NetworkSpec.Limit := by
        show s.taken + 1 < 2 ^ 64
        scalar_tac
      simp only [bind_ok, uncurry_apply_pair]
      step with arrive_spec c m s inv r p notes room as ⟨x1, ha1⟩
      obtain ⟨m1, notes1⟩ := x1
      dsimp only at ha1
      obtain ⟨ds, hds, hdm⟩ := ha1.notes_eq
      simp only [uncurry_apply_pair, bind_ok]
      have r1 := NetReach.arrive r m.«at».val (bytesOf p) attached room
      have hunf : NetworkSpec.take s m.«at».val ((p :: ps).map bytesOf) [] =
          ((NetworkSpec.take (NetworkSpec.arrive s m.«at».val (bytesOf p)).1 m.«at».val
              (ps.map bytesOf) []).1,
            (NetworkSpec.arrive s m.«at».val (bytesOf p)).2.toList ++
              (NetworkSpec.take (NetworkSpec.arrive s m.«at».val (bytesOf p)).1 m.«at».val
                (ps.map bytesOf) []).2.1,
            (NetworkSpec.take (NetworkSpec.arrive s m.«at».val (bytesOf p)).1 m.«at».val
              (ps.map bytesOf) []).2.2) := by
        rw [List.map_cons, NetReach.take_cons, iteT room]
      apply WP.spec_mono (ih m1 _ ha1.inv r1 notes1 (by rw [ha1.at_eq]; exact attached))
      intro x hx
      obtain ⟨ds2, hds2, hdm2⟩ := hx.notes_eq
      have hinv2 := hx.inv
      have hreach2 := hx.reach
      have href2 := hx.refused_eq
      rw [ha1.at_eq] at hinv2 hreach2 href2 hdm2
      exact
        { inv := by rw [hunf]; exact hinv2
          reach := by rw [hunf]; exact hreach2
          refused_eq := by rw [hunf]; exact href2
          notes_eq :=
            ⟨ds ++ ds2, by rw [hds2, hds, List.append_assoc], by
              rw [hunf]; simp only [List.map_append]; rw [hdm, hdm2]⟩
          config_eq := hx.config_eq.trans ha1.config_eq
          at_eq := hx.at_eq.trans ha1.at_eq }
    · rename_i hge
      have full : ¬ s.taken + 1 < NetworkSpec.Limit := by
        show ¬ s.taken + 1 < 2 ^ 64
        scalar_tac
      have ht : NetworkSpec.take s m.«at».val ((p :: ps).map bytesOf) [] =
          (s, [], (p :: ps).map bytesOf) := by
        rw [List.map_cons, NetReach.take_cons, iteF full]
      simp only [bind_ok, spec_ok, built]
      exact
        { inv := by rw [ht]; exact inv
          reach := by rw [ht]; exact r
          refused_eq := by rw [ht]
          notes_eq := ⟨[], (List.append_nil _).symm, by rw [ht]; rfl⟩
          config_eq := rfl
          at_eq := rfl }

/-- Taking a batch from the current port refines the spec's `take`: the
machine stands for the model's next state, the packets left with the host
are the ones the model refuses, and the notes added are the model's. -/
theorem take_spec (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State)
    (inv : Inv c m s) (r : NetReach.Reach c s)
    (inputs : List Packet) (notes : List (fictionet_network.Dropped Packet))
    (attached : m.«at».val < c.links.length) :
    fictionet_network.Network.take mem listSource collect m inputs notes ⦃ x =>
      Taken c m s inputs notes x.1 x.2.1 x.2.2 ⦄ := by
  unfold fictionet_network.Network.take
  apply WP.spec_bind (take_loop_spec c inputs m s inv r notes attached)
  intro x hx
  rcases x with ⟨c0, v, r0, rest1⟩
  rcases rest1 with ⟨i, t, i2, rest2⟩
  rcases rest2 with ⟨i3, i4, c1, rest3⟩
  rcases rest3 with ⟨inputs1, notes1⟩
  exact (spec_ok _).2 hx

end NetTake
