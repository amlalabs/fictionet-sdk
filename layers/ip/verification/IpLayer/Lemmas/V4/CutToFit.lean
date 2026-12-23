import FictionetLayerIp.Groups.v4_cut_to_fit
import Library

/-! # What `v4::cut_to_fit` answers

`v4::cut_to_fit` (`layers/ip/src/v4.rs`) gives the longest part of a quote that fits the MTU after
an IPv4 header and the first eight octets of an ICMP message (`v4_cut_to_fit_runs`): the whole quote
when it fits (`v4_cut_to_fit_whole`). IP's other files read these;
the stack's proofs open it in `StackProofs/Effect/CutToFit.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerV4

private theorem header_and_type : v4.HEADER + 8#usize = ok 28#usize := by
  have named : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  obtain ⟨sum, run, value⟩ := Library.usize_add_ok 20#usize 8#usize (by scalar_tac)
  rw [named, run]; congr 1; exact UScalar.eq_of_val_eq value

/-- `v4.cut_to_fit` keeps the first octets of the quote, as many as the MTU has room for. -/
theorem v4_cut_to_fit_runs (mtu : Usize) (quote : Slice U8) : ∃ cut,
    v4.cut_to_fit mtu quote = ok cut ∧ cut.val = quote.val.take (mtu.val - 28) := by
  have room : (core.num.Usize.saturating_sub mtu 28#usize).val = mtu.val - 28 :=
    Library.usize_saturating_sub_val mtu 28#usize
  unfold v4.cut_to_fit
  rw [header_and_type, bind_ok, lift, bind_ok]
  dsimp only
  by_cases long : Slice.len quote > core.num.Usize.saturating_sub mtu 28#usize
  · rw [ite_eq_left long]
    have inside : (core.num.Usize.saturating_sub mtu 28#usize).val ≤ quote.length := Nat.le_of_lt long
    obtain ⟨cut, run, value, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := core.num.Usize.saturating_sub mtu 28#usize } quote inside)
    exact ⟨cut, run, by rw [value, room]; simp [List.slice]⟩
  · rw [ite_eq_right long]
    refine ⟨quote, rfl, (List.take_of_length_le ?_).symm⟩
    rw [← room]
    exact Nat.le_of_not_lt long

/-- A quote that fits is not cut. -/
theorem v4_cut_to_fit_whole {mtu : Usize} {quote : Slice U8} (fits : 28 + quote.length ≤ mtu.val) :
    v4.cut_to_fit mtu quote = ok quote := by
  obtain ⟨cut, run, value⟩ := v4_cut_to_fit_runs mtu quote
  rw [List.take_of_length_le (by have : quote.val.length = quote.length := rfl; omega)] at value
  rw [run, Slice.ext _ _ value]

end IpLayerV4
