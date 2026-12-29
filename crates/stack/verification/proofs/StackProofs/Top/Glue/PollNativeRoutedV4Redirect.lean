import StackProofs.Top.Glue.PollNativeRoutedRedirectInv
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostRules
import StackProofs.Top.Glue.RedirectLowGateway
import IpLayer.Top.Routed.StaticHop4
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Echo.V4Echo

/-! What the native IPv4 Redirect handler reads of a message and writes to the paths, over
arbitrary static routes, default routers and Redirects. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedV4Redirect

variable {im : IpMemory}

theorem frameKey_of_onPath4_routed {f : StackBoundary.Frame} {k : PathKey}
    (h : OnPath4 f k) : Whole.frameKey f = k := by
  unfold Whole.frameKey; have hne6 : byteAt f.bytes 0 / 16 ≠ 6 := by rw [h.2.1]; decide
  simp [hne6, h.2.2]

theorem slice_be32_ok (sl : Slice U8) {bs : List UInt8} (hw : wire sl.val = bs)
    (i0 i1 i2 i3 : Usize) (off : Nat)
    (hi0 : i0.val = off) (hi1 : i1.val = off + 1) (hi2 : i2.val = off + 2) (hi3 : i3.val = off + 3)
    (hlen : off + 4 ≤ sl.length) :
    ∃ b0 b1 b2 b3 : U8,
      Slice.index_usize sl i0 = ok b0 ∧ Slice.index_usize sl i1 = ok b1 ∧
      Slice.index_usize sl i2 = ok b2 ∧ Slice.index_usize sl i3 = ok b3 ∧
      (core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3])).val = be32 bs off := by
  obtain ⟨b0, hb0, hb0v⟩ := slice_idx_ok sl i0 off hi0 (by omega)
  obtain ⟨b1, hb1, hb1v⟩ := slice_idx_ok sl i1 (off + 1) hi1 (by omega)
  obtain ⟨b2, hb2, hb2v⟩ := slice_idx_ok sl i2 (off + 2) hi2 (by omega)
  obtain ⟨b3, hb3, hb3v⟩ := slice_idx_ok sl i3 (off + 3) hi3 (by omega)
  refine ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, ?_⟩
  have hg : ∀ k (hk : k < sl.length), sl.val[k]? = some (sl.val[k]'(by simpa [Slice.length] using hk)) :=
    fun k hk => List.getElem?_eq_getElem (by simpa [Slice.length] using hk)
  rw [u32_from_be_bytes_val, Array.make_val, ← hw]; unfold be32 beNat byteAt wire
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
    List.getElem?_map, hg off (by omega), hg (off + 1) (by omega), hg (off + 2) (by omega), hg (off + 3) (by omega),
    Option.map_some, ← hb0v, ← hb1v, ← hb2v, ← hb3v]; rfl

theorem source4_eq_natBytes_of_be32 {bs : List UInt8} {u : U32}
    (hlen : 16 ≤ bs.length) (hbe : u.val = be32 bs 12) :
    source4 bs = natBytes 4 u.val := by
  have h4 : (source4 bs).length = 4 := by simp [source4, slice]; omega
  rw [← natBytes_addr4 (source4 bs) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
  have hbn : beNat (source4 bs) 0 4 = u.val := by
    rw [hbe]; unfold source4 be32
    simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [List.getElem?_take, List.getElem?_drop]
  rw [hbn, Nat.mod_eq_of_lt (u32_lt u)]

/-- Route-table update installing the new IPv4 Redirect, in the place of `router`, while keeping all IPv6 route
entries. -/
def routedRedirectPaths (st : HostPaths) (kq : PathKey) (gw router : U32) : HostPaths :=
  { st with routes := ⟨kq, natBytes 4 gw.val, some (natBytes 4 router.val)⟩ :: st.routes.filter (fun e => e.key.ipv6) }

theorem routedRedirectPaths_route_hit (st : HostPaths) (kq : PathKey) (gw router : U32) :
    (routedRedirectPaths st kq gw router).route kq = some ⟨kq, natBytes 4 gw.val, some (natBytes 4 router.val)⟩ := by
  simp [routedRedirectPaths, HostPaths.route]

end RoutedV4Redirect

#print axioms routedRedirectPaths_route_hit

end StackGlue.Poll
