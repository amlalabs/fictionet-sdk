import StackProofs.Top.Glue.PollNativeIpAdmissionRechecked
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

private theorem hold6_fits {deprecated : Bool} (fits : host.v6_len.val ≤ 4)
    (run : Host.hold6 (ipMem R MB) host deprecated = ok after) : after.v6_len.val ≤ 4 := by
  unfold Host.hold6 at run
  obtain ⟨out, looped, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  exact hold6_loop_fits _ host 0#usize (Nat.le_refl _) fits looped

/-- `Ip::apply6` after a report wrote `six`: the IPv6 addresses and default router are the
configured ones that the link allows; every owed IPv6 message is checked again. -/
theorem IpOwedKept.apply6 {now : U64}
    (asked : fictionet_core.layer.call_time call.now = ok now) (starts : ReportStart call ip.host) {six : Configured6}
    (report : SixReported ip.host.six call.op six true) (ends : done.host = call.after.host)
    (run : Ip.apply6 (ipMem R MB) { ip with host := { ip.host with six := six } } now = ok done) :
    IpOwedKept call ip.host done.host [.family .V6] := by
  refine fun book here_ => (?_ : IpOwedKept call ip.host done.host [.family .V6]) book here_
  have fits4_ := here_.fits4
  unfold Ip.apply6 at run
  obtain ⟨preferred, prefers, run⟩ := Library.bind_ok_inv run
  obtain ⟨installed, installs, run⟩ := Library.bind_ok_inv run
  have first := native_hold6_address_frame (ipMem R MB) prefers
  have second := native_hold6_address_frame (ipMem R MB) installs
  have fits : installed.v6_len.val ≤ 4 := hold6_fits (hold6_fits (by simp) prefers) installs
  obtain ⟨gateway, choice, run⟩ := Library.bind_ok_inv run
  have chosen : gateway = if installed.six.gateway != 0#u128 then installed.six.gateway else installed.six.router := by
    split at choice <;> rename_i is <;> rw [← Library.ok_inj choice] <;> simp only [is, ↓reduceIte, Bool.false_eq_true]
  obtain ⟨checked, checking, run⟩ := Library.bind_ok_inv run
  obtain ⟨changes, counting, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have frame : installed = { ip.host with six := six, v6 := installed.v6, v6_len := installed.v6_len } := by
    rw [second, first]
  have counted {changed : StackDifftest.StackHost R MB} (last : IpOwedRecheck call .V6 ip.host changed checked now) :
      IpOwedKept call checked { checked with six := { checked.six with changes := changes } } :=
    have same : { checked with six := { checked.six with changes := changes } } = call.after.host := ends
    have stage : IpOwedPause call checked { checked with six := { checked.six with changes := changes } } :=
      same.symm ▸ .counted last (Library.ok_inj counting) same
    (IpOwedQuiet.of_fields stage (.inl rfl) (.inl rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).kept
  have fits4 : installed.v4_len.val ≤ 4 := by rw [frame]; exact fits4_
  let changed : StackDifftest.StackHost R MB := { installed with
    config := { installed.config with gateway6 := gateway }
    last6 := (0#u128, 0#u128, none)
    last6_until := core.num.U64.MAX }
  have applied : Applied6 ip.host six changed :=
    ⟨preferred, installed, prefers, installs, by simp only [changed, chosen]⟩
  have settings : ∀ other, other ≠ .V6 →
      (ipAdmissionView ip.host).SameSettings other (ipAdmissionView changed) := by
    intro other four
    cases other with
    | V6 => exact (four rfl).elim
    | V4 => simp only [changed]; rw [frame]; exact ⟨rfl, rfl, rfl, rfl⟩
  have ring : changed.icmp = ip.host.icmp := by simp only [changed]; rw [frame]
  have clock : changed.now = ip.host.now := by simp only [changed]; rw [frame]
  have moved (here : call.clock ip.host.now) : call.clock changed.now := by rw [clock]; exact here
  rcases branch_inv checking with ⟨_, checking⟩ | ⟨empty, checking⟩
  · exact IpOwedKept.andThen (IpOwedKept.revalidate (changed := changed) (.reported starts asked report applied (.inl checking)) moved ring
      settings fits4 fits checking) (counted (.reported starts asked report applied (.inl checking)))
  · have none : changed.icmp.len = 0#usize := UScalar.eq_of_val_eq (by simpa using empty)
    cases Library.ok_inj checking
    exact IpOwedKept.andThen (IpOwedKept.revalidate_none (after := changed) (.reported starts asked report applied (.inr ⟨none, rfl⟩))
      moved ring none settings fits4 fits) (counted (.reported starts asked report applied (.inr ⟨none, rfl⟩)))

end StackGlue.Poll
