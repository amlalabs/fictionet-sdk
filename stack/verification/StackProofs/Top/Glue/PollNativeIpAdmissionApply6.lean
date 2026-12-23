import StackProofs.Top.Glue.PollNativeIpAdmissionKept
import IpLayer.Lemmas.NativeApply6Owed

/-! The IPv6 addresses or the IPv6 default router change by what the link reports: every owed
IPv6 message is checked again at the host with the new ones, and no IPv4 message is touched. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerDropTo
open StackEffect.Tx (ipMem)
open StackDriven (ipMem_laws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB}
  {ip done : StackEffect.StackIp R MB}

private theorem add6_frame {cidr : Cidr6} {added : Bool}
    (run : Host.add6 (ipMem R MB) host cidr = ok (added, after)) : after.six = host.six := by
  unfold Host.add6 at run
  iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases limits : host.address_limits with
    | mk first second =>
    simp only [limits] at run
    rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
    · rw [← (Library.ok_pair_inj run).2]
    · iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      rw [← (Library.ok_pair_inj run).2]
  · rw [← (Library.ok_pair_inj run).2]

/-- One more IPv6 address is held only while there is a place for it. -/
private theorem add6_fits {cidr : Cidr6} {added : Bool} (fits : host.v6_len.val ≤ 4)
    (run : Host.add6 (ipMem R MB) host cidr = ok (added, after)) : after.v6_len.val ≤ 4 := by
  unfold Host.add6 at run
  iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  · obtain ⟨⟨places, write⟩, places_, run⟩ := Library.bind_ok_inv run
    have room : places.length = 4 := by
      have is := congrArg Prod.fst (Library.ok_inj (show ok (Array.to_slice_mut host.v6) = ok (places, write)
        from places_))
      rw [← show (Array.to_slice_mut host.v6).1 = places from is]
      simp [Array.to_slice_mut]
    cases limits : host.address_limits with
    | mk first second =>
    simp only [limits] at run
    rcases branch_inv run with ⟨_, run⟩ | ⟨open_, run⟩
    · rw [← (Library.ok_pair_inj run).2]; exact fits
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
      rw [← (Library.ok_pair_inj run).2]
      change count.val ≤ 4
      have small : host.v6_len.val < 4 := by
        have below : ¬ host.v6_len ≥ Slice.len places := fun high => open_ (by simp [high])
        have length : (Slice.len places).val = 4 := by rw [Slice.len_val]; exact room
        have : ¬ (Slice.len places).val ≤ host.v6_len.val := below
        omega
      obtain ⟨total, sum, value⟩ := ok_of_spec (Usize.add_spec (x := host.v6_len) (y := 1#usize) (by scalar_tac))
      cases Library.ok_inj (sum.symm.trans counted)
      rw [value]
      exact small
  · rw [← (Library.ok_pair_inj run).2]; exact fits

/-- The addresses the code holds have places for them. -/
private theorem hold6_loop_fits {deprecated : Bool} :
    ∀ (fuel : Nat) (host : StackDifftest.StackHost R MB) (cursor : Usize) {out : _},
      host.six.len.val - cursor.val ≤ fuel → host.v6_len.val ≤ 4 →
      Host.hold6_loop (ipMem R MB) host deprecated cursor = ok out → out.2.2.2.2.1.val ≤ 4 := by
  intro fuel
  induction fuel with
  | zero =>
    intro host cursor out enough fits run
    rw [Host.hold6_loop, ite_eq_right (by scalar_tac)] at run
    rw [← Library.ok_inj run]; exact fits
  | succ fuel ih =>
    intro host cursor out enough fits run
    rw [Host.hold6_loop] at run
    rcases branch_inv run with ⟨active, run⟩ | ⟨_, run⟩
    swap
    · rw [← Library.ok_inj run]; exact fits
    iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, selected, run⟩ := Library.bind_ok_inv run
    obtain ⟨after, stepped, run⟩ := Library.bind_ok_inv run
    have value : after.val = cursor.val + 1 := by
      obtain ⟨_, sum, value⟩ := ok_of_spec (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      rw [Library.ok_inj (stepped.symm.trans sum)]; exact value
    have kept : next.v6_len.val ≤ 4 ∧ next.six = host.six := by
      rcases branch_inv selected with ⟨_, selected⟩ | ⟨_, selected⟩
      · obtain ⟨_, _, selected⟩ := Library.bind_ok_inv selected
        obtain ⟨⟨_, _⟩, added, selected⟩ := Library.bind_ok_inv selected
        cases Library.ok_inj selected
        exact ⟨add6_fits fits added, by rw [add6_frame added]⟩
      · cases Library.ok_inj selected; exact ⟨fits, rfl⟩
    refine ih next after ?_ kept.1 run
    have : cursor.val < host.six.len.val := active
    rw [kept.2, value]; omega

end StackGlue.Poll
