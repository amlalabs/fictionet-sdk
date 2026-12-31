import FictionetProtoIpCounted.ipv4_put32
import FictionetProtoIpCounted.ipv4_put64
import CoreProofs.Lemmas.CountedBound
import FictionetProtoIpCounted.ipv4_write
import FictionetProtoIpCounted.ipv4_write_fragment
import FictionetProtoIpCounted.ipv6_fragment_octets
import FictionetProtoIpCounted.ipv6_put_fixed
import FictionetProtoIpCounted.ipv6_write

/-! # Work of fixed-width array copies

Each copied source is an array of a statically known size. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

theorem lifted_array_slice_length {α : Type} {n : Usize} (a : Array α n) {s : Slice α}
    (h : (lift (Array.to_slice a) : Result (Slice α)) = ok s) :
    s.length = n.val := by
  have he : ok (Array.to_slice a) = ok s := h
  rw [ok.injEq] at he
  rw [← he]
  exact Array.length_to_slice a

theorem ipv4.put32.work (out : Slice U8) (j : Usize) (value : U32) :
    Bounded (ipv4.put32 out j value) 6 := by
  unfold ipv4.put32
  have hsize : ∀ (a : Array U8 4#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 4 :=
    fun a _ h => lifted_array_slice_length a h
  bound_done

theorem ipv4.put64.work (out : Slice U8) (j : Usize) (value : U64) :
    Bounded (ipv4.put64 out j value) 10 := by
  unfold ipv4.put64
  have hsize : ∀ (a : Array U8 8#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 8 :=
    fun a _ h => lifted_array_slice_length a h
  bound_done

theorem ipv6.put_fixed.work (out : Slice U8) (header : ipv6.Outgoing) (payload : U16) :
    Bounded (ipv6.put_fixed out header payload) 43 := by
  unfold ipv6.put_fixed
  have h4 : ∀ (a : Array U8 4#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 4 :=
    fun a _ h => lifted_array_slice_length a h
  have h2 : ∀ (a : Array U8 2#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 2 :=
    fun a _ h => lifted_array_slice_length a h
  have h16 : ∀ (a : Array U8 16#usize) s,
      (lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 16 :=
    fun a _ h => lifted_array_slice_length a h
  bound_done

theorem ipv4.write.work
  (out : Slice Std.U8) (header : ipv4.Outgoing) :
    Bounded (ipv4.write out header) 100 := by
  unfold ipv4.write
  bound_done

theorem ipv4.write_fragment.work (out : Slice U8) (header : ipv4.Outgoing) (more : Bool) (offset : U16) :
    Bounded (ipv4.write_fragment out header more offset) 100 := by
  unfold ipv4.write_fragment
  bound_done

theorem ipv6.fragment_octets.work (fragment : ipv6.Fragment) : Bounded (ipv6.fragment_octets fragment) 1 := by
  unfold ipv6.fragment_octets
  bound_done

theorem ipv6.write.work
  (out : Slice Std.U8) (header : ipv6.Outgoing) :
    Bounded (ipv6.write out header) 45 := by
  unfold ipv6.write
  bound_done

end fictionet_proto_ip.Counted
