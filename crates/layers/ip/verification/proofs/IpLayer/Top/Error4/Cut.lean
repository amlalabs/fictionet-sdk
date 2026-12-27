import FictionetLayerIp.Groups.v4_cut_to_fit
import IpLayer.Lemmas.Wire
import Library

/-! # The part of an error's quote that is sent

`v4::cut_to_fit` (`crates/layers/ip/src/v4.rs`) gives the first octets of the datagram an ICMP error is about, as many
as the path of the error and 576 octets have room for after an IPv4 header and the first eight octets of an ICMP message
(`cut_to_fit_runs`). That is a quote as RFC 1122 3.2.2 wants it (`Quotes`), or such a quote cut to the MTU of the host's
link (`QuoteSent`): `cut_to_fit_quotes`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The path to `target`, as the host reads it, is no longer than the MTU of its link, and no shorter than that MTU or 552
octets. -/
def PathRoom4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (target : U32) : Prop :=
  ∃ payload, Host.payload_max4 mem host target = ok payload ∧
    min 552 host.config.mtu.val ≤ payload.val + 20 ∧ payload.val + 20 ≤ host.config.mtu.val

private theorem header_and_type : v4.HEADER + 8#usize = ok 28#usize := by
  have named : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  obtain ⟨sum, run, value⟩ := Library.usize_add_ok 20#usize 8#usize (by scalar_tac)
  rw [named, run]; congr 1; exact UScalar.eq_of_val_eq value

/-- `v4.cut_to_fit` keeps the first octets of the datagram, as many as the path and 576 octets have room for. -/
theorem cut_to_fit_runs {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {target : U32} (path : PathRoom4 mem host target) (datagram : Slice U8) :
    ∃ data most, v4.cut_to_fit mem host target datagram = ok data ∧ data.val = datagram.val.take (most - 28) ∧
      min 552 host.config.mtu.val ≤ most ∧ most ≤ min 576 host.config.mtu.val := by
  obtain ⟨payload, read, least, greatest⟩ := path
  have named : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have cast : (UScalar.cast .Usize payload).val = payload.val := by scalar_tac
  obtain ⟨whole, added, wholeValue⟩ := Library.usize_add_ok (UScalar.cast .Usize payload) 20#usize (by
    rw [cast]; exact Nat.le_trans greatest (by scalar_tac))
  replace wholeValue : whole.val = payload.val + 20 := by rw [wholeValue, cast]; rfl
  obtain ⟨most, chosen, mostValue⟩ : ∃ most : Usize,
      (if whole < 576#usize then ok whole else ok 576#usize) = ok most ∧ most.val = min 576 whole.val := by
    split <;> exact ⟨_, rfl, by scalar_tac⟩
  have room : (core.num.Usize.saturating_sub most 28#usize).val = most.val - 28 :=
    Library.usize_saturating_sub_val most 28#usize
  suffices cut : ∃ data, v4.cut_to_fit mem host target datagram = ok data ∧ data.val = datagram.val.take (most.val - 28) by
    obtain ⟨data, run, value⟩ := cut
    exact ⟨data, most.val, run, value, by omega, by omega⟩
  unfold v4.cut_to_fit
  rw [read, bind_ok, lift, bind_ok, named, added, bind_ok, chosen, bind_ok, ← named, header_and_type, bind_ok, lift,
    bind_ok]
  dsimp only
  by_cases long : Slice.len datagram > core.num.Usize.saturating_sub most 28#usize
  · rw [ite_eq_left long]
    have inside : (core.num.Usize.saturating_sub most 28#usize).val ≤ datagram.length := Nat.le_of_lt long
    obtain ⟨cut, run, value, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := core.num.Usize.saturating_sub most 28#usize } datagram inside)
    exact ⟨cut, run, by rw [value, room]; simp [List.slice]⟩
  · rw [ite_eq_right long]
    refine ⟨datagram, rfl, (List.take_of_length_le ?_).symm⟩
    rw [← room]
    exact Nat.le_of_not_lt long

/-- What `v4.cut_to_fit` keeps, with the headers of the message, is at most 576 octets. -/
theorem cut_to_fit_short {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {target : U32} {datagram data : Slice U8}
    (run : v4.cut_to_fit mem host target datagram = ok data) : data.length ≤ 548 := by
  unfold v4.cut_to_fit at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨most, chosen, run⟩ := Library.bind_ok_inv run
  rw [header_and_type, bind_ok, lift, bind_ok] at run
  have few : most.val ≤ 576 := by split at chosen <;> cases Library.ok_inj chosen <;> scalar_tac
  have room : (core.num.Usize.saturating_sub most 28#usize).val = most.val - 28 :=
    Library.usize_saturating_sub_val most 28#usize
  dsimp only at run
  split at run
  · rename_i long
    obtain ⟨cut, ran, _, length⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := core.num.Usize.saturating_sub most 28#usize } datagram (Nat.le_of_lt long))
    cases Library.ok_inj (run.symm.trans ran)
    dsimp only at length
    omega
  · rename_i fits
    cases Library.ok_inj run
    have := Nat.le_of_not_lt fits
    change datagram.length ≤ _ at this
    omega

/-- `data` is the quote `whole`, or the part of it an MTU of `mtu` has room for when all of it does not fit. -/
def QuoteSent (mtu : Nat) (whole data : Slice U8) : Prop :=
  data = whole ∨ (mtu < 28 + whole.length ∧ 28 + whole.length ≤ 65535 ∧
    data.val = whole.val.take (mtu - 28))

/-- `whole` is a quote of the datagram `orig` as RFC 1122 3.2.2 wants it, the least one unless a message with all of it fits
`mtu`, and no more than an error has room for. -/
structure Quotes (mtu : Nat) (orig : List UInt8) (whole : Slice U8) : Prop where
  quote : Icmp4Quote orig (wire whole.val)
  tight : whole.length ≤ v4HeaderLen orig + 8 ∨ 28 + whole.length ≤ mtu
  short : whole.length ≤ 548

/-- `v4.cut_to_fit` gives the part of a quote that is sent, and it fits the MTU. -/
theorem cut_to_fit_quotes {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {target : U32} (path : PathRoom4 mem host target)
    (room : 28 ≤ host.config.mtu.val) (datagram : Slice U8) :
    ∃ whole data, v4.cut_to_fit mem host target datagram = ok data ∧ QuoteSent host.config.mtu.val whole data ∧
      Quotes host.config.mtu.val (wire datagram.val) whole ∧ 28 + data.length ≤ host.config.mtu.val := by
  obtain ⟨data, most, run, value, low, high⟩ := cut_to_fit_runs path datagram
  have length : data.length = min (most - 28) datagram.length := by
    show data.val.length = _
    rw [value, List.length_take]
  have size : (wire datagram.val).length = datagram.length := wire_length _
  set least := v4HeaderLen (wire datagram.val) + 8 with leastIs
  have few : least ≤ 68 := by unfold v4HeaderLen v4Ihl at leastIs; omega
  by_cases enough : min datagram.length least ≤ most - 28
  · refine ⟨data, data, run, .inl rfl, ⟨⟨?_, ?_⟩, .inr (by omega), by omega⟩, by omega⟩
    · rw [value, wire_take]; exact List.take_prefix _ _
    · rw [wire_length, size, ← leastIs]; show _ ≤ data.length; omega
  · have fits : (datagram.val.take least).length ≤ Usize.max := by rw [List.length_take]; scalar_tac
    let whole := Slice.from (datagram.val.take least) fits
    have wholeIs : whole.val = datagram.val.take least := Slice.from_val ..
    have wholeLength : whole.length = min least datagram.length := by
      show whole.val.length = _
      rw [wholeIs, List.length_take]
    refine ⟨whole, data, run, .inr ⟨by omega, by omega, ?_⟩, ⟨⟨?_, ?_⟩, .inl (by omega), by omega⟩, by omega⟩
    · rw [wholeIs, List.take_take, value]
      congr 1
      omega
    · rw [wholeIs, wire_take]; exact List.take_prefix _ _
    · rw [wire_length, size, ← leastIs]; show _ ≤ whole.length; omega

/-- A quote of a datagram whose header can be trusted starts with that header. -/
theorem quote_header {orig quote : List UInt8} (quoted : Icmp4Quote orig quote) (trusted : V4HeaderTrusted orig) :
    quote.length ≥ 20 ∧ v4Version quote = 4 ∧ v4Ihl quote ≥ 5 ∧ quote.length ≥ v4HeaderLen quote := by
  obtain ⟨⟨rest, rfl⟩, least⟩ := quoted
  obtain ⟨long, version, ihl, header, _⟩ := trusted
  have some_ : 0 < quote.length := by omega
  have first : byteAt (quote ++ rest) 0 = byteAt quote 0 := by
    unfold byteAt; rw [List.getElem?_append_left some_]
  simp only [v4HeaderLen, v4Version, v4Ihl, first] at version ihl header least ⊢
  omega

/-- What is sent is no longer than the whole quote. -/
theorem QuoteSent.length_le {mtu : Nat} {whole data : Slice U8} (quoted : QuoteSent mtu whole data) :
    data.length ≤ whole.length := by
  rcases quoted with rfl | ⟨_, _, cut⟩
  · exact Nat.le_refl _
  · show data.val.length ≤ whole.val.length
    rw [cut, List.length_take]; exact Nat.min_le_right _ _

end IpLayerTop
