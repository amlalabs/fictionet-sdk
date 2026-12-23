import FictionetLayerIp.Groups.v4_cut_to_fit
import Library

/-! # The part of an error's quote that is sent

`v4::cut_to_fit` (`layers/ip/src/v4.rs`) gives the longest part of a quote that fits the MTU after
an IPv4 header and the first eight octets of an ICMP message (`cut_to_fit_runs`): the whole quote
when it fits (`cut_to_fit_whole`), and always one that `QuoteSent` describes (`cut_to_fit_sent`).
The stack's other files read these; IP's own proofs open it in `IpLayer/Lemmas/V4/CutToFit.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace StackEffect

private theorem header_and_type : v4.HEADER + 8#usize = ok 28#usize := by
  have named : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  obtain ⟨sum, run, value⟩ := Library.usize_add_ok 20#usize 8#usize (by scalar_tac)
  rw [named, run]; congr 1; exact UScalar.eq_of_val_eq value

/-- `v4.cut_to_fit` keeps the first octets of the quote, as many as the MTU has room for. -/
theorem cut_to_fit_runs (mtu : Usize) (quote : Slice U8) : ∃ cut,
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
theorem cut_to_fit_whole {mtu : Usize} {quote : Slice U8} (fits : 28 + quote.length ≤ mtu.val) :
    v4.cut_to_fit mtu quote = ok quote := by
  obtain ⟨cut, run, value⟩ := cut_to_fit_runs mtu quote
  rw [List.take_of_length_le (by have : quote.val.length = quote.length := rfl; omega)] at value
  rw [run, Slice.ext _ _ value]

/-- `data` is the quote `whole`, or the part of it an MTU of `mtu` has room for when all of it does not fit. -/
def QuoteSent (mtu : Nat) (whole data : Slice U8) : Prop :=
  data = whole ∨ (mtu < 28 + whole.length ∧ 28 + whole.length ≤ 65535 ∧
    data.val = whole.val.take (mtu - 28))

/-- `v4.cut_to_fit` gives the part of a quote that is sent, and it fits the MTU. -/
theorem cut_to_fit_sent {mtu : Usize} {whole : Slice U8} (room : 28 ≤ mtu.val)
    (short : 28 + whole.length ≤ 65535) :
    ∃ data, v4.cut_to_fit mtu whole = ok data ∧ QuoteSent mtu.val whole data ∧
      28 + data.length ≤ mtu.val := by
  by_cases fits : 28 + whole.length ≤ mtu.val
  · exact ⟨whole, cut_to_fit_whole fits, .inl rfl, fits⟩
  · obtain ⟨cut, ran, value⟩ := cut_to_fit_runs mtu whole
    refine ⟨cut, ran, .inr ⟨by omega, short, value⟩, ?_⟩
    have : cut.length = min (mtu.val - 28) whole.length := by
      show cut.val.length = _
      rw [value, List.length_take]
    omega

/-- What is sent is no longer than the whole quote. -/
theorem QuoteSent.length_le {mtu : Nat} {whole data : Slice U8} (quoted : QuoteSent mtu whole data) :
    data.length ≤ whole.length := by
  rcases quoted with rfl | ⟨_, _, cut⟩
  · exact Nat.le_refl _
  · show data.val.length ≤ whole.val.length
    rw [cut, List.length_take]; exact Nat.min_le_right _ _

end StackEffect
