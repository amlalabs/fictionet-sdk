import FictionetLayerLink
import Library

/-! # `Link::forget_failure`, the one place proofs read it

`forget_failure` ends the hold after a failed lookup of an address: no place remembers that failure any
more. A lookup whose requests are spent waits for the failure its place remembers, so the link's next ARP
work can be due sooner. `forget_failure_effect` states a run as `ForgetFailureRun`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The row `n` once its place no longer remembers a failure of `address`. -/
def unfailed (address : U32) (n : Neighbour) : Neighbour :=
  { n with failed := if n.failed.address = address then NO_NEIGHBOUR.failed else n.failed }

/-- The effect relation of `Link::forget_failure`. -/
inductive ForgetFailureRun (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) : Link M A N O N6 R6 D6 Ow OU → Prop
  | ran {rows left : Slice Neighbour} {back : Slice Neighbour → N} {due : U64}
      (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours = ok (rows, back))
      (forgets : Link.forget_failure_loop address rows 0#usize = ok left)
      (next : Link.next_arp mem { s with neighbours := back left } = ok due) :
      ForgetFailureRun s address
        { s with neighbours := back left, arp_due := if due < s.arp_due then due else s.arp_due }

theorem forget_failure_effect (s s' : Link M A N O N6 R6 D6 Ow OU) (address : U32) :
    Link.forget_failure mem s address = ok s' ↔ ForgetFailureRun mem s address s' := by
  have sooner (t : N) (due : U64) :
      (if due < s.arp_due then ok { s with neighbours := t, arp_due := due } else ok { s with neighbours := t }) =
        ok { s with neighbours := t, arp_due := if due < s.arp_due then due else s.arp_due } := by
    split <;> rfl
  unfold Link.forget_failure
  constructor
  · intro h
    obtain ⟨⟨rows, back⟩, asMut, h⟩ := Library.bind_ok_inv h
    obtain ⟨left, forgets, h⟩ := Library.bind_ok_inv h
    obtain ⟨due, next, h⟩ := Library.bind_ok_inv h
    cases Result.ok_injective ((sooner _ _).symm.trans h)
    exact .ran asMut forgets next
  · rintro ⟨asMut, forgets, next⟩
    exact Library.bind_eq_ok.mpr ⟨_, asMut, Library.bind_eq_ok.mpr ⟨_, forgets,
      Library.bind_eq_ok.mpr ⟨_, next, sooner _ _⟩⟩⟩

/-- `forget_failure` changes only the ARP cache and when its next work is due. -/
theorem ForgetFailureRun.frame {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U32}
    (run : ForgetFailureRun mem s address s') :
    s' = { s with neighbours := s'.neighbours, arp_due := s'.arp_due } := by
  cases run
  rfl

end LinkEffect
