import IpLayer.Lemmas.V6.Arrive.V6FragmentHeaderRead
import IpLayer.Lemmas.V6.Arrive.V6KeepMoves
import IpLayer.Lemmas.V6.Field.DecodeFragmentProps
import IpLayer.Lemmas.V6.Reasm.V6ReassembledStatic

/-! # A reassembly that ends in a fragment of another

`v6.completed` goes on with such a packet as `v6.gather` does with the same fragment that comes whole. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
  {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64} {i : Usize}
  {a : fictionet_core.layer.Arrival
    (fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    fictionet_interface_packets.Taken}
  {p : Slice U8} {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}

/-- `v6.gather` can read every fragment that the header check lets through. -/
theorem DecodeFragmentProps.reads (props : DecodeFragmentProps c e4 e6 g4 g6 p h at_f) :
    ∃ f start from_ data, GatherReads p h at_f f start from_ data := by
  have fits := props.header_fits
  have within := props.end_le
  have most : p.length ≤ Usize.max := by scalar_tac
  have word : (65536 : Nat) ≤ Usize.max := by clear * -; scalar_tac
  have eight : (8#usize : Usize).val = 8 := rfl
  obtain ⟨of, read, spec⟩ := ok_of_spec (Ipv6Write.ipv6_fragment_read p at_f)
  cases of with
  | none => exact absurd (show p.length < at_f.val + 8 from spec) (by omega)
  | some f =>
    obtain ⟨-, -, -, -, -, small⟩ := v6_fragment_header_read p at_f f read
    have offset : (UScalar.cast .Usize f.offset : Usize).val = f.offset.val := U16.cast_Usize_val_eq f.offset
    obtain ⟨start, start_run, _⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .Usize f.offset) (y := 8#usize)
      (by rw [UScalar.max_USize_eq, eight]; omega))
    obtain ⟨from_, from_run, from_val⟩ := ok_of_spec (Usize.add_spec (x := at_f) (y := 8#usize) (by omega))
    obtain ⟨data, data_run, _⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := from_, «end» := h.end } p (by show from_.val ≤ h.end.val; omega) within)
    exact ⟨f, start, from_, data, read, start_run, from_run, data_run⟩

/-- A reassembly that ends in no fragment ends there. -/
theorem v6_completed_once (ran : v6.reassembled mem s now i = ok ((a, none), s')) :
    v6.completed mem s now i = ok (a, s') := by
  rw [v6.completed, v6.completed_loop, ran, bind_ok]; rfl

/-- One that ends in a fragment goes on as that fragment does. -/
theorem V6MadeFragment.completed {cfg : HostConfig} {k : Key} {entry : Reassembly}
    {r r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cast : fictionet_interface_packets.LinkCast}
    {made : Slice U8} (nested : V6MadeFragment mem cfg s now i k entry r r1 cast made h at_f)
    (c : Config) (laws : MemLaws mem) (clock : s.host.now = now) (ran : v6.gather mem { s with reasm := r1 } now cast made h at_f = ok (a, s')) :
    v6.completed mem s now i = ok (a, s') := by
  obtain ⟨f, start, from_, data, reads⟩ := (decode_fragment_props c [] ⟨[], [], []⟩ [] [] made h at_f nested.decoded nested.tail).reads
  unfold v6.gather at ran
  obtain ⟨⟨next, ip⟩, keep, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  have goes := v6_nested_of_keep laws nested.wf nested.inside nested.used nested.not_held nested.freed nested.unit reads
    clock cast keep
  have at_now : ip.host.now = now := by
    have moves := (IpLayerMoves.v6_keep_moves laws keep).moves.host
    have low := moves.clock
    have high := moves.late
    dsimp only at low high
    rw [clock] at low high
    exact UScalar.eq_of_val_eq (by omega)
  rw [v6.completed, v6.completed_loop, nested.run, goes]
  simp only [bind_ok, Std.uncurry_apply_pair]
  cases next with
  | none => exact ran
  | some next => rw [at_now] at ran; exact ran

end IpLayerV6
