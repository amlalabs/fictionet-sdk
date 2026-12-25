import IpLayer.Lemmas.V6.Arrive.V6FragmentHeaderRead
import IpLayer.Lemmas.V6.Arrive.V6GatherRun

/-! # The fragment as `v6.keep` reads it and as the rules read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV6

/-- What `v6.keep` reads of the fragment `p` is what the rules read: `piece6` and the datagram's key. -/
structure Piece6 (p : Slice U8) (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (f : fictionet_proto_ip.ipv6.Fragment) (start from_ : Usize) (data : Slice U8) : Prop where
  key_eq : keyOf (gatherKey h f) =
    .v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val)
  from_eq : from_.val = at_f.val + 8
  start_eq : (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val).start = start.val
  aligned : start.val % 8 = 0
  bytes : (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val).bytes = wire data.val
  finish : (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val).finish = start.val + data.length
  more : (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val).more = f.more
  next : f.next_header.val = fragNext (wire p.val) at_f.val

theorem GatherReads.piece {p : Slice U8} {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}
    {f : fictionet_proto_ip.ipv6.Fragment} {start from_ : Usize} {data : Slice U8}
    (reads : GatherReads p h at_f f start from_ data) (long : 40 ≤ p.length)
    (end_eq : h.end.val = limit6 (wire p.val)) (source : h.source.val = v6Src (wire p.val))
    (destination : h.destination.val = v6Dst (wire p.val)) : Piece6 p h at_f f start from_ data := by
  obtain ⟨-, next, offset, more, id, -⟩ := v6_fragment_header_read p at_f f reads.fragment
  have from_eq : from_.val = at_f.val + 8 := by
    have sum := UScalar.add_equiv at_f 8#usize
    rw [reads.data_at] at sum
    exact sum.2.1
  have start_eq : start.val = f.offset.val * 8 := by
    have product := UScalar.mul_equiv (UScalar.cast .Usize f.offset) 8#usize
    rw [show (UScalar.cast .Usize f.offset).mul 8#usize = ok start from reads.start] at product
    exact product.2.1.trans (congrArg (· * 8) (U16.cast_Usize_val_eq f.offset))
  obtain ⟨-, -, value, -⟩ := reads.within
  have long' : 40 ≤ (wire p.val).length := by rwa [wire_length]
  have start_ : (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val).start = start.val := by
    rw [start_eq, offset, Nat.mul_comm]; rfl
  have bytes : (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val).bytes = wire data.val := by
    rw [value, ← end_eq, from_eq]
    show slice (wire p.val) (at_f.val + 8) (h.end.val - (at_f.val + 8)) = _
    unfold slice List.slice
    simp [wire_take, wire_drop]
  exact
    { key_eq := by unfold keyOf; dsimp only; rw [source6_eq _ long', destination6_eq _ long', ← source, ← destination, id]
      from_eq := from_eq
      start_eq := start_
      aligned := by omega
      bytes := bytes
      finish := by unfold Fragment.finish; rw [start_, bytes, wire_length]
      more := more.symm
      next := next }

end IpLayerV6
