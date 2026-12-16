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

private theorem redirect_bind {α β : Type} {x : Result α} {a : α}
    {f : α → Result β} {r : Result β} (run : x = ok a) (rest : f a = r) :
    (do let value ← x; f value) = r := by
  rw [run, bind_ok, rest]

/-- Native delivery of a validated Redirect settles pending responses before
applying the handler's routing and owed-frame updates. -/
theorem native_v4_deliver_redirect
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (hgw : r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false))
    (now : U64) (normalized : callNow now = now) (aged : q.aged = s.host.now.val)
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
    (cast : v4.Cast4) :
    let t := max now.val s.host.now.val
    ∃ host state pre host',
      NativeArrivalSettlePost c e4 e6 r4 r6 g4 g6 s q now host state pre ∧
      v4.deliver (ipMem R MB) s.host now h { cast := cast, link := link } p = ok (.Done, host') ∧
      ((host' = host ∧ LeftOwed (ipMem R MB) s.host now) ∨
        ∃ sg action paths owed,
          (∀ gw, sg = some gw → ∃ dst,
            LongestPrefixRoute4 (r4.map toSpecRoute4) dst t (some gw.bv)) ∧
          Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) ipChoices state
            (.icmp4 t (wire p.val) (castOf link) .none action []) { state with paths := paths, owed := owed } ∧
          host'.now.val = t ∧
          IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } { state with paths := paths, owed := owed } ∧
          (r4 = [] ∨ NoStaleRoute4 (redirOf host') paths) ∧ host'.limit.last = s.host.limit.last) := by
  let mem := ipMem R MB
  let t := max now.val s.host.now.val
  have hlen : (wire p.val).length = p.length := wire_length p.val
  have hp1v : v4Protocol (wire p.val) = 1 := by rw [← hpr, icmp]; rfl
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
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
  have notShort : ¬ (Slice.len msg < 8#usize) := by change ¬ msg.length < 8; omega
  obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
  obtain ⟨code, hcode_op, hcode_eq⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
  have hbt0 : byteAt (payload4 (wire p.val)) 0 = kind.val := by
    rw [← hmsg_w, hkind_eq]; unfold byteAt wire
    simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
  have kindEq : kind = 5#u8 := UScalar.eq_of_val_eq (hbt0.symm.trans ht5)
  let redirectK : StackHost R MB → Result (fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken × StackHost R MB) := fun hx => do
    let (now1, host2) ← Host.tick mem hx now
    let host3 ← if host2.routes4_len != 0#usize then Host.set_now mem host2 now1 else ok host2
    let host4 ← v4.handle_redirect mem host3 h.source msg
    ok (fictionet_core.layer.Arrival.Done, host4)
  have deliveryPrefix : v4.deliver mem s.host now h { cast := cast, link := link } p =
      (if s.host.icmp.len > 0#usize then do
        let host ← Host.settle_owed mem s.host now
        if host.icmp.len > 0#usize then ok (.Done, host) else redirectK host
      else redirectK s.host) := by
    unfold v4.deliver v4.icmp
    simp only [hicmp_n, icmp, ↓reduceIte, taken, bind_ok, hmsg_op, hcsum_op, sumZero, notShort,
      decide_false, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, hkind_op, hcode_op, kindEq]
    rfl
  obtain ⟨host, state, pre, settled⟩ := native_settle_owed_for_arrival hinv now normalized aged
  have settledRun : Host.settle_owed mem s.host now = ok host := settled.run
  have normalizedVal : min now.val (U64.max - 1) = now.val := by rw [← callNow_val, normalized]
  have noStale : r4 = [] ∨ NoStaleRoute4 (redirOf host) state.paths := by
    unfold NoStaleRoute4 at *
    rw [settled.keepsRedirect, settled.keepsRoutes]
    exact hns
  by_cases left : 0#usize < host.icmp.len
  · have start : 0#usize < s.host.icmp.len := by
      change 0 < host.icmp.len.val at left
      change 0 < s.host.icmp.len.val
      by_cases noEvents : pre = []
      · rw [← (settled.unchanged noEvents).1]; exact left
      · have := settled.dropped noEvents; omega
    refine ⟨host, state, pre, host, settled, ?_, Or.inl ⟨rfl, settled.left left⟩⟩
    rw [deliveryPrefix, ite_eq_left start]
    exact redirect_bind settledRun (ite_eq_left left)
  · have hzero : host.icmp.len.val = 0 := by
      change ¬ 0 < host.icmp.len.val at left
      omega
    obtain ⟨eff, host1, ticks, clock, effVal, _, _, limit, _, ring, redirect, beforeRedirect⟩ :=
      native_tick_and_set_now4 settled.inv now
    have atTime : host1.now.val = t := by
      have lower := settled.clock_ge
      have upper := settled.clock_le
      rw [clock, effVal, normalizedVal]
      change max now.val host.now.val = max now.val s.host.now.val
      omega
    have noStale' : r4 = [] ∨ NoStaleRoute4 (redirOf host1) state.paths := by
      rw [redirect]; exact noStale
    have emptyOwed : state.owed = [] := List.eq_nil_of_length_eq_zero (by
      rw [beforeRedirect.owed.frames_len, ring]; exact hzero)
    obtain ⟨d, meaning, payload⟩ := hmean_ex
    obtain ⟨host', action, paths, owed, sg, redirected⟩ :=
      native_v4_handle_redirect beforeRedirect noStale' hgw (Or.inr (Or.inl emptyOwed))
        (wire p.val) hwf hwh hclean hp1v (castOf link) haddr d meaning payload
        h.source hsrc msg hmsg_w h8m hcv ht5 t
    have redirectRun : redirectK host = ok (.Done, host') := by
      obtain ⟨clock0, host0, tick⟩ := host_tick_val mem host now
      have assoc : ∀ {β : Type} (f : StackHost R MB → Result β),
          (do let (now1, host0') ← Host.tick mem host now
              let host2 ← if host0'.routes4_len != 0#usize then Host.set_now mem host0' now1 else ok host0'
              f host2) =
          ((do let (now1, host0') ← Host.tick mem host now
               if host0'.routes4_len != 0#usize then Host.set_now mem host0' now1 else ok host0') >>= f) := by
        intro β f
        rw [tick.run, bind_ok, bind_ok]
        rfl
      dsimp only [redirectK]
      rw [assoc, ticks, bind_tc_ok, redirected.run]
      simp only [bind_ok]
    have run : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host') := by
      rw [deliveryPrefix]
      by_cases start : 0#usize < s.host.icmp.len
      · rw [ite_eq_left start]
        exact redirect_bind settledRun ((ite_eq_right left).trans redirectRun)
      · have noEvents : pre = [] := by
          by_contra nonempty
          have := settled.dropped nonempty
          change ¬ 0 < s.host.icmp.len.val at start
          omega
        simp only [start, ↓reduceIte]
        rw [← (settled.unchanged noEvents).1]
        exact redirectRun
    have recv : RecvIcmp4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none)
        (wire p.val) (castOf link) .none := by
      refine RecvIcmp4QuotedFields.none_of fun quoted => ?_
      have quote := quoted.error_quote
      rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at quote
      cases quote
    refine ⟨host, state, pre, host', settled, run, Or.inr
      ⟨sg, action, paths, owed, ?_, ?_, ?_, redirected.inv, redirected.no_stale noStale', ?_⟩⟩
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
      exact congrArg (fun lim => lim.last) (limit.trans settled.keepsLimit)

#print axioms native_v4_deliver_redirect

end StackGlue.Poll
