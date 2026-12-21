import StackProofs.Top.Glue.PollNativeRoutedLiftV4Echo
import StackProofs.Top.Glue.PollNativeRoutedLiftArrival

/-! # A whole IPv4 Echo Request to an address of the host, held or taken in

The clock moves before the answer, so the host asks again whether it sends from the address. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem echo_bind {α β : Type} {x : Result α} {a : α}
    {f : α → Result β} {r : Result β} (run : x = ok a) (rest : f a = r) :
    (do let value ← x; f value) = r := by
  rw [run, bind_ok, rest]

/-- Native delivery of a validated Echo Request: it waits while a message is owed; or it is
answered from the address asked; or the route that took that address in has ended, and
nothing is sent. -/
theorem native_v4_deliver_echo_routed {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (now : U64) (normalized : callNow now = now) (aged : q.aged = s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hwh : Whole4 (wire p.val)) (hclean : Clean4 (wire p.val))
    (haddr : Addressed4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) (castOf link))
    (own : (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)).local4 (destination4 (wire p.val)) = true)
    (hhl : h.header_len.val = v4HeaderLen (wire p.val))
    (htl : h.total_len.val = v4TotalLength (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val)) (hdst : h.destination.val = v4Dst (wire p.val))
    (hpr : h.protocol.val = v4Protocol (wire p.val)) (icmp : h.protocol = 1#u8)
    (hmean_ex : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val))
    (h8 : 8 ≤ (payload4 (wire p.val)).length) (hcv : ChecksumVerifies (payload4 (wire p.val)))
    (ht8 : byteAt (payload4 (wire p.val)) 0 = 8) (hc0 : byteAt (payload4 (wire p.val)) 1 = 0) :
    let t := max now.val s.host.now.val
    ∃ host state pre host',
      ((s.host.icmp.count.val ≤ s.host.icmp.len.val ∧
          RoutedArrivalSettlePost (times := times) c e4 e6 r4 r6 g4 g6 s q now host state pre) ∨
        (s.host.icmp.len.val < s.host.icmp.count.val ∧ host = s.host ∧ state = q ∧ pre = [])) ∧
      v4.deliver (ipMem R MB) s.host now h { cast := .Ours, link := link } p = ok (.Done, host') ∧
      ((host' = host ∧ LeftOwed (ipMem R MB) s.host now) ∨
        ∃ host1, host1.now.val = t ∧ host'.now = host1.now ∧ redirOf host' = redirOf host ∧
          IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host1 } state ∧
          ((host' = host1 ∧ (ipAdmissionView host1).sends4 h.destination = false) ∨
          ∃ action owe,
            Whole.Step (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
                (selectRoute4 r4 h.source host1.now) none) (takenFor4 host1 (wire p.val))) ipChoices state
              (.icmp4 t (wire p.val) (castOf link) .none action owe) { state with owed := state.owed ++ owe } ∧
            IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host' } { state with owed := state.owed ++ owe })) := by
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
  have hbt1 : byteAt (payload4 (wire p.val)) 1 = code.val := by
    rw [← hmsg_w, hcode_eq]; unfold byteAt wire
    simp [List.getElem?_eq_getElem (show 1 < msg.val.length by simpa [Slice.length] using (show 1 < msg.length by omega))]
  have kindEq : kind = 8#u8 := UScalar.eq_of_val_eq (hbt0.symm.trans ht8)
  have codeEq : code = 0#u8 := UScalar.eq_of_val_eq (hbt1.symm.trans hc0)
  obtain ⟨i2, hi2, hi2v⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
  obtain ⟨i3, hi3, hi3v⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
  obtain ⟨i5, hi5, hi5v⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
  obtain ⟨i6, hi6, hi6v⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
  let idU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3])
  let sqU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6])
  have hid_eq : idU.bv = BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 4) := by
    apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
    have hval : idU.val = i2.val * 256 + i3.val := by
      dsimp only [idU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]; simp [Wire.beNat]
    have hbe : be16 (payload4 (wire p.val)) 4 = i2.val * 256 + i3.val := by
      rw [← hmsg_w]; unfold be16 beNat byteAt wire
      simp [List.range_succ, hi2v, hi3v,
        List.getElem?_eq_getElem (show 4 < msg.val.length by simpa [Slice.length] using (show 4 < msg.length by omega)),
        List.getElem?_eq_getElem (show 5 < msg.val.length by simpa [Slice.length] using (show 5 < msg.length by omega))]
    rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i2; have := u8_lt i3; omega)]
  have hsq_eq : sqU.bv = BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 6) := by
    apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
    have hval : sqU.val = i5.val * 256 + i6.val := by
      dsimp only [sqU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]; simp [Wire.beNat]
    have hbe : be16 (payload4 (wire p.val)) 6 = i5.val * 256 + i6.val := by
      rw [← hmsg_w]; unfold be16 beNat byteAt wire
      simp [List.range_succ, hi5v, hi6v,
        List.getElem?_eq_getElem (show 6 < msg.val.length by simpa [Slice.length] using (show 6 < msg.length by omega)),
        List.getElem?_eq_getElem (show 7 < msg.val.length by simpa [Slice.length] using (show 7 < msg.length by omega))]
    rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i5; have := u8_lt i6; omega)]
  have hmean_echo : icmp4Meaning (payload4 (wire p.val)) =
      some (.echo 0 idU.bv sqU.bv ((payload4 (wire p.val)).drop 8)) := by
    unfold icmp4Meaning icmp4MinLength icmpType icmpCode
    rw [ht8, hc0, ← hid_eq, ← hsq_eq]; simp [show ¬ (payload4 (wire p.val)).length < 8 by omega]
  let echoK : StackHost R MB → Result (fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken × StackHost R MB) := fun hx => do
    let (now1, host2) ← Host.tick mem hx now
    let host3 ← if host2.routes4_len != 0#usize then Host.set_now mem host2 now1 else ok host2
    let i2 ← Slice.index_usize msg 4#usize
    let i3 ← Slice.index_usize msg 5#usize
    let i4 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3]))
    let i5 ← Slice.index_usize msg 6#usize
    let i6 ← Slice.index_usize msg 7#usize
    let i7 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6]))
    let host4 ← v4.echo mem host3 h { identifier := i4, sequence := i7 } p
    ok (fictionet_core.layer.Arrival.Done, host4)
  have deliveryPrefix : v4.deliver mem s.host now h { cast := .Ours, link := link } p =
      (if s.host.icmp.len >= s.host.icmp.count then do
        let host ← Host.settle_owed mem s.host now
        if host.icmp.len >= host.icmp.count then ok (.Done, host) else echoK host
      else echoK s.host) := by
    unfold v4.deliver v4.icmp
    simp only [hicmp_n, icmp, ↓reduceIte, taken, bind_ok, hmsg_op, hcsum_op, sumZero, notShort,
      decide_false, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, hkind_op, hcode_op, kindEq, codeEq,
      decide_true, Bool.true_and]
    rfl
  have normalizedVal : min now.val (U64.max - 1) = now.val := by rw [← callNow_val, normalized]
  -- The answer from a host whose reply ring has room: `s.host` itself, or the settled one.
  have echoFrom : ∀ (hx : StackHost R MB) (st : Whole.State),
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := hx } st →
      (r4 = [] ∨ NoStaleRoute4 (redirOf hx) st.paths) →
      hx.icmp.len.val < hx.icmp.count.val →
      s.host.now.val ≤ hx.now.val → hx.now.val ≤ max now.val s.host.now.val →
      ∃ host', echoK hx = ok (.Done, host') ∧
        ∃ host1, host1.now.val = t ∧ host'.now = host1.now ∧ redirOf host' = redirOf hx ∧
          IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host1 } st ∧
          ((host' = host1 ∧ (ipAdmissionView host1).sends4 h.destination = false) ∨
          ∃ action owe,
            Whole.Step (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
                (selectRoute4 r4 h.source host1.now) none) (takenFor4 host1 (wire p.val))) ipChoices st
              (.icmp4 t (wire p.val) (castOf link) .none action owe) { st with owed := st.owed ++ owe } ∧
            IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host' } { st with owed := st.owed ++ owe }) := by
    intro hx st hinvx noStale room lower upper
    obtain ⟨eff, host1, ticks, clock, effVal, _, _, _, _, ring, redirect, beforeEcho⟩ :=
      native_routed_tick_and_set_now4 hinvx now
    have atTime : host1.now.val = t := by
      rw [clock, effVal, normalizedVal]
      change max now.val hx.now.val = max now.val s.host.now.val
      omega
    have noStale' : r4 = [] ∨ NoStaleRoute4 (redirOf host1) st.paths := by
      rw [redirect]; exact noStale
    obtain ⟨d, meaning, payload⟩ := hmean_ex
    let s1 : StackDriven.IpState R MB := { s with host := host1 }
    have before1 : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s1 st := beforeEcho
    obtain ⟨reads1, _⟩ := before1.reading
    have destFacts := hostTaking4_local hinv hwf.1 own
    rw [show wireDestination4 (wire p.val) = h.destination from word4_of hdst] at destFacts
    -- What the answer is, and that it is the native one.
    obtain ⟨host', echoed, nowKept, redirKept, result⟩ : ∃ host',
        v4.echo mem host1 h { identifier := idU, sequence := sqU } p = ok host' ∧ host'.now = host1.now ∧
        redirOf host' = redirOf host1 ∧
        ((host' = host1 ∧ (ipAdmissionView host1).sends4 h.destination = false) ∨
        ∃ act owe, Answer4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
              (selectRoute4 r4 h.source host1.now) none) (takenFor4 host1 (wire p.val)))
            ipChoices t st.paths (wire p.val) (castOf link) act owe st.paths ∧
          Addressed4 (hostTaking4 c e4 e6 g4 g6 host1 (wire p.val)) (wire p.val) (castOf link) ∧
          IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host' } { st with owed := st.owed ++ owe }) := by
      cases sends : (ipAdmissionView host1).sends4 h.destination with
      | false =>
        exact ⟨host1, native_v4_echo_silent (s := s1) reads1 h _ p (by
          have : (payload4 (wire p.val)).length = v4TotalLength (wire p.val) - v4HeaderLen (wire p.val) := by
            unfold payload4 slice; simp only [List.length_take, List.length_drop]; unfold v4HeaderLen at *; omega
          omega) (by omega) sends, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
      | true =>
        obtain ⟨same_, addressed1⟩ := takenFor4_later (s1 := s1) hinv before1 hwf.1 hsrc hdst haddr own sends
        obtain ⟨host', run, _, nowKept, redirKept, outcome⟩ := native_v4_echo_from (s := s1) before1 noStale' h
          { identifier := idU, sequence := sqU } p (wire p.val) rfl hwf hwh hclean (taken_source_route_allowed taken)
          hp1v (castOf link) sends (by rw [same_]; exact addressed1) destFacts hhl htl hsrc hdst d meaning payload h8
          hcv ht8 hc0 hmean_echo t
        rw [same_] at outcome
        refine ⟨host', run, nowKept, redirKept, .inr ?_⟩
        rcases outcome with ⟨full, _⟩ | ⟨act, owe, answer, inv⟩
        · change host1.icmp.len.val = host1.icmp.count.val at full
          rw [ring] at full
          exact absurd full (Nat.ne_of_lt room)
        · exact ⟨act, owe, answer, addressed1, inv⟩
    have echoRun : echoK hx = ok (.Done, host') := by
      obtain ⟨clock0, host0, tick⟩ := host_tick_val mem hx now
      have assoc : ∀ {β : Type} (f : StackHost R MB → Result β),
          (do let (now1, host0') ← Host.tick mem hx now
              let host2 ← if host0'.routes4_len != 0#usize then Host.set_now mem host0' now1 else ok host0'
              f host2) =
          ((do let (now1, host0') ← Host.tick mem hx now
               if host0'.routes4_len != 0#usize then Host.set_now mem host0' now1 else ok host0') >>= f) := by
        intro β f
        rw [tick.run, bind_ok, bind_ok]
        rfl
      dsimp only [echoK]
      rw [assoc, ticks, bind_tc_ok]
      simp only [hi2, hi3, hi5, hi6, lift, bind_ok]
      change (do let finish ← v4.echo mem host1 h { identifier := idU, sequence := sqU } p; ok (layer.Arrival.Done, finish)) = _
      rw [echoed, bind_tc_ok]
    refine ⟨host', echoRun, host1, atTime, nowKept, redirKept.trans redirect, beforeEcho, ?_⟩
    refine result.imp_right fun ⟨act, owe, answer, addressed1, inv⟩ => ⟨act, owe, ?_, inv⟩
    have recv : RecvIcmp4 (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
        (selectRoute4 r4 h.source host1.now) none) (takenFor4 host1 (wire p.val))) (wire p.val) (castOf link) .none := by
      refine RecvIcmp4QuotedFields.none_of fun quoted => ?_
      have quote := quoted.error_quote
      rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at quote
      cases quote
    exact StepIcmp4Facts.step (paths := st.paths) (owed' := st.owed) {
      icmp_protocol := hp1v
      accepted := ⟨⟨hwf, hwh, addressed1, hclean⟩, taken_source_route_allowed taken⟩
      recv_icmp := recv
      answer := answer
      rerouted := rerouted_refl _ _ _
      state_eq := by simp [RfcFormIpReading.ipHostChoices] }
  by_cases full : s.host.icmp.count.val ≤ s.host.icmp.len.val
  · obtain ⟨host, state, pre, settled⟩ := native_settle_owed_for_routed_arrival hinv now normalized aged
    have settledRun : Host.settle_owed mem s.host now = ok host := settled.run
    have start : s.host.icmp.len >= s.host.icmp.count := full
    by_cases left : host.icmp.count.val ≤ host.icmp.len.val
    · have countPos : 0 < host.icmp.count.val := settled.inv.owed.count_pos
      refine ⟨host, state, pre, host, Or.inl ⟨full, settled⟩, ?_,
        Or.inl ⟨rfl, settled.left (by omega)⟩⟩
      rw [deliveryPrefix, ite_eq_left start]
      exact echo_bind settledRun (ite_eq_left (show host.icmp.len >= host.icmp.count from left))
    · have noStale : r4 = [] ∨ NoStaleRoute4 (redirOf host) state.paths := by
        unfold NoStaleRoute4 at *
        rw [settled.keepsRedirect, settled.keepsRoutes]
        exact hns
      obtain ⟨host', echoRun, rest⟩ :=
        echoFrom host state settled.inv noStale (by omega) settled.clock_ge settled.clock_le
      refine ⟨host, state, pre, host', Or.inl ⟨full, settled⟩, ?_, Or.inr rest⟩
      rw [deliveryPrefix, ite_eq_left start]
      exact echo_bind settledRun
        ((ite_eq_right (show ¬ host.icmp.len >= host.icmp.count from left)).trans echoRun)
  · obtain ⟨host', echoRun, rest⟩ :=
      echoFrom s.host q hinv hns (by omega) (le_refl _) (Nat.le_max_right _ _)
    refine ⟨s.host, q, [], host', Or.inr ⟨by omega, rfl, rfl, rfl⟩, ?_, Or.inr rest⟩
    rw [deliveryPrefix, ite_eq_right (show ¬ s.host.icmp.len >= s.host.icmp.count from full)]
    exact echoRun

#print axioms native_v4_deliver_echo_routed

end StackGlue.Poll
