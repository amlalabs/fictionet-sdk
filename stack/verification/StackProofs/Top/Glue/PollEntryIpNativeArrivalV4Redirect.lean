import IpLayer.Effect.V4.DeliverIcmp
import StackProofs.Top.Glue.PollEntryIpNativeArrivalSettle
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Icmp
import StackProofs.Top.Glue.PollEntryIpNativeV4Redirect

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Native delivery of a validated Redirect applies the handler's routing and owed-frame updates,
whatever the host owes. -/
theorem native_v4_deliver_redirect
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (hstage1 : r4 = [] ∨ q.owed = [] ∨ s.host.redirect4_set = false)
    (now : U64) (normalized : callNow now = now)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hwh : Whole4 (wire p.val)) (hclean : Clean4 (wire p.val))
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val))
    (htl : h.total_len.val = v4TotalLength (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val))
    (hpr : h.protocol.val = v4Protocol (wire p.val)) (icmp : h.protocol = 1#u8)
    (hmean_ex : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val))
    (h8 : 8 ≤ (payload4 (wire p.val)).length) (hcv : ChecksumVerifies (payload4 (wire p.val)))
    (ht5 : byteAt (payload4 (wire p.val)) 0 = 5)
    (cast : v4.Cast4)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    let t := max now.val s.host.now.val
    ∃ (host' : StackHost R MB) (sg : Option U32) (action : Icmp4Action) (paths : HostPaths)
        (owed : List StackBoundary.Frame),
      v4.deliver (ipMem R MB) s.host now h { cast := cast, link := link } p = ok (.Done, host') ∧
      (∀ gw, sg = some gw → ∃ dst,
        LongestPrefixRoute4 (r4.map toSpecRoute4) dst t (some gw.bv)) ∧
      Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) ipChoices q
        (.icmp4 t (wire p.val) (castOf link) .none action []) { q with paths := paths, owed := owed } ∧
      host'.now.val = t ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } { q with paths := paths, owed := owed } ∧
      (r4 = [] ∨ NoStaleRoute4 (redirOf host') paths) ∧ host'.limit.last = s.host.limit.last := by
  let mem := ipMem R MB
  let t := max now.val s.host.now.val
  have hlen : (wire p.val).length = p.length := wire_length p.val
  have hp1v : v4Protocol (wire p.val) = 1 := by rw [← hpr, icmp]; rfl
  have hhl_tl : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.fields.header_le_total
  have htl_le : v4TotalLength (wire p.val) ≤ p.length := by rw [← hlen]; exact hwf.fields.total_le_len
  obtain ⟨msg, hmsg_op, hmsg_eq, hmsg_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := h.header_len, «end» := h.total_len } ⦃ sl =>
        sl.val = p.val.slice h.header_len.val h.total_len.val ∧ sl.length = h.total_len.val - h.header_len.val ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hmsg_w : wire msg.val = payload4 (wire p.val) := by
    rw [hmsg_eq, hhl, htl]; unfold payload4 slice v4HeaderLen; simp only [List.slice, wire_take, wire_drop]
  have hmsg_wlen : (payload4 (wire p.val)).length = msg.length := by rw [← hmsg_w, wire_length]
  obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
  have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire p.val)) := by rw [← hmsg_w]; exact hcsum_iff
  have h8m : 8 ≤ msg.length := by omega
  have sumZero : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
  obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
  have hbt0 : byteAt (payload4 (wire p.val)) 0 = kind.val := by
    rw [← hmsg_w, hkind_eq]; unfold byteAt wire
    simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
  have kindEq : kind = 5#u8 := UScalar.eq_of_val_eq (hbt0.symm.trans ht5)
  have isRedirect : IpEffect.IcmpDatagram h p msg 0#u16 :=
    ⟨taken, icmp, hmsg_op, by rw [hcsum_op, sumZero]⟩
  have normalizedVal : min now.val (U64.max - 1) = now.val := by rw [← callNow_val, normalized]
  obtain ⟨eff, host1, ticks, clock, effVal, _, _, limit, _, ring, redirect, beforeRedirect⟩ :=
    native_tick_and_set_now4 hinv now
  have atTime : host1.now.val = t := by rw [clock, effVal, normalizedVal]
  have noStale' : r4 = [] ∨ NoStaleRoute4 (redirOf host1) q.paths := by
    rw [redirect]; exact hns
  have stage1 : r4 = [] ∨ q.owed = [] ∨ host1.redirect4_set = false := by
    refine hstage1.imp id (Or.imp id fun off => ?_)
    have same := redirect
    unfold redirOf at same
    rw [off] at same
    by_contra on
    simp [Bool.eq_true_of_not_eq_false on] at same
  obtain ⟨d, meaning, payload⟩ := hmean_ex
  obtain ⟨host', action, paths, owed, sg, redirected⟩ :=
    native_v4_handle_redirect (plain4 := plain4) beforeRedirect noStale' stage1
      (wire p.val) hwf hwh hclean hp1v (castOf link) haddr d meaning payload
      h.source hsrc msg hmsg_w h8m hcv ht5 t
  have run : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host') := by
    rw [IpEffect.deliver_redirect_eq mem s.host now _ isRedirect h8m (by rw [hkind_op, kindEq]),
      show IpEffect.ticked4 mem s.host now = ok host1 from ticks, bind_ok, redirected.run]
    exact bind_ok _ _
  have recv : RecvIcmp4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none)
      (wire p.val) (castOf link) .none := by
    refine RecvIcmp4QuotedFields.none_of fun quoted => ?_
    have quote := quoted.error_quote
    rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at quote
    cases quote
  refine ⟨host', sg, action, paths, owed, run, ?_, ?_, ?_, redirected.inv, redirected.no_stale noStale', ?_⟩
  · intro gw isGateway
    change ∃ dst, LongestPrefixRoute4 (r4.map toSpecRoute4) dst t (some gw.bv)
    rw [← atTime]
    exact redirected.route_ok gw isGateway
  · exact StepIcmp4Facts.step (paths := paths) (owed' := owed) {
      icmp_protocol := hp1v
      accepted := ⟨⟨hwf, hwh, haddr, hclean⟩, taken_source_route_allowed taken⟩
      recv_icmp := recv
      answer := redirected.answer
      rerouted := redirected.rerouted
      state_eq := by simp [RfcFormIpReading.ipHostChoices] }
  · exact (congrArg (fun time : U64 => time.val) redirected.now_kept).trans atTime
  · rw [redirected.limit_last]
    exact congrArg (fun lim => lim.last) limit

#print axioms native_v4_deliver_redirect

end StackGlue.Poll
