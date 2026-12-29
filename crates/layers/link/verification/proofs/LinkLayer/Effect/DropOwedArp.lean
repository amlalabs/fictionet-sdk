import LinkLayer.Effect.SweepOwed
import LinkLayer.Lemmas.Arp.SweepOwed

/-! # `Link::drop_owed_arp`: the replies owed that say one address is at this host go -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

open LinkMarkFree (bind_congr' ite_congr')

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The frame says that `address` is at this host. -/
def claims (address : U32) : Owed → Bool
  | .Arp out => decide (out.sender = address)
  | .Nd _ => false

private theorem drop_arp_round (size : Usize) (address : U32) (s : Link M A N O N6 R6 D6 Ow OU) (k : Usize) :
    Link.drop_owed_arp_loop mem s address size k =
      sweepRound mem (fun _ item => ok (claims address item)) size
        (fun s k => Link.drop_owed_arp_loop mem s address size k) s k := by
  rw [Link.drop_owed_arp_loop.eq_1]
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine bind_congr' fun _ => bind_congr' fun _ => bind_congr' fun item => ?_
  cases item with
  | Arp out => by_cases same : out.sender = address <;> simp [claims, same]
  | Nd _ => rfl

theorem drop_owed_arp_effect (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) (s' : Link M A N O N6 R6 D6 Ow OU) :
    Link.drop_owed_arp mem s address = ok s' ↔
      ∃ ring, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring ∧
        SweepOwed mem (fun _ item => ok (claims address item)) ring.len s 0#usize s' := by
  unfold Link.drop_owed_arp
  constructor
  · intro run
    obtain ⟨ring, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨row, loop, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact ⟨ring, read, (sweep_effect (drop_arp_round mem ring.len address) _ _ _).mp loop⟩
  · rintro ⟨ring, read, sweep⟩
    have loop := (sweep_effect (drop_arp_round mem ring.len address) _ _ _).mpr sweep
    simp only [read, Std.bind_ok, loop]
    rfl

theorem drop_owed_arp_frame {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U32}
    (run : Link.drop_owed_arp mem s address = ok s') :
    s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } := by
  obtain ⟨_, _, sweep⟩ := (drop_owed_arp_effect mem s address s').mp run
  exact sweep_frame sweep

theorem drop_owed_arp_no_more {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U32}
    (run : Link.drop_owed_arp mem s address = ok s') : s'.owed_len.val ≤ s.owed_len.val := by
  obtain ⟨_, _, sweep⟩ := (drop_owed_arp_effect mem s address s').mp run
  exact sweep_no_more sweep

/-- With no frame owed it changes nothing. -/
theorem drop_owed_arp_none {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U32} (none : s.owed_len = 0#usize)
    (run : Link.drop_owed_arp mem s address = ok s') : s' = s := by
  obtain ⟨_, _, sweep⟩ := (drop_owed_arp_effect mem s address s').mp run
  have empty : ¬ (0#usize : Usize) < s.owed_len := by rw [none]; decide
  cases sweep with
  | past _ => rfl
  | keep at_ => exact absurd at_.here empty
  | drop at_ => exact absurd at_.here empty

/-- It reads the ring of frames owed alone: a link with the same ones is changed in the same way. -/
theorem drop_owed_arp_ring (s t : Link M A N O N6 R6 D6 Ow OU) (address : U32)
    (owed : t.owed = s.owed) (start : t.owed_start = s.owed_start) (len : t.owed_len = s.owed_len) :
    Link.drop_owed_arp mem t address =
      Link.drop_owed_arp mem s address >>= fun r => ok (withRing t r) := by
  have same : t = withRing t s := by cases t; simp only at owed start len; subst owed start len; rfl
  unfold Link.drop_owed_arp
  simp only [bind_tc_eq, Std.bind_assoc, owed]
  refine bind_congr' fun ring => ?_
  refine (congrArg (Std.bind · _) ((congrArg (Link.drop_owed_arp_loop mem · address ring.len 0#usize) same).trans
    (sweep_ring (drop_arp_round mem ring.len address) t s (fun _ _ => rfl) _ s 0#usize
      (le_refl _)))).trans ?_
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' fun row => ?_
  simp only [LinkMarkFree.uncurry_eta, Std.bind_ok]
  rfl

/-- `Link::drop_owed_arp` on `s` answers `s'`: the replies that claim `address` are gone, the other frames
keep their order. -/
structure DropOwedArpDone (s : lm.State) (address : U32) (s' : lm.State) : Prop where
  run : Link.drop_owed_arp lm.mem s address = ok s'
  start : s'.owed_start.val < 8
  len : s'.owed_len.val ≤ s.owed_len.val
  owed : owedRing s' = (owedRing s).filter fun item => !claims address item

theorem drop_owed_arp_spec (s : lm.State) (address : U32) (start : s.owed_start.val < 8)
    (len : s.owed_len.val ≤ 8) : ∃ s', DropOwedArpDone s address s' := by
  obtain ⟨s', sweep⟩ := sweep_total (gone := fun _ item => ok (claims address item)) (fun _ item => ⟨_, rfl⟩) _ s
    0#usize start len (le_refl _)
  obtain ⟨start', len', -⟩ := sweep_sublist sweep start len
  refine ⟨s', { run := ?_, start := start', len := len', owed := (sweep_filter sweep start len).trans (by simp) }⟩
  exact (drop_owed_arp_effect lm.mem s address s').mpr ⟨_, mem_owed_ref _, by rw [owed_slice_len]; exact sweep⟩

end LinkEffect
