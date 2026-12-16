import StackProofs.Top.Glue.PollNativeRoutedLiftV4Echo
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Drop

/-! Actual local IPv4 Echo Request on the reached routed IP state. -/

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

/-- Native delivery of a validated local Echo Request either proceeds after
settlement or leaves the packet for a later call while a response is pending. -/
theorem native_v4_deliver_echo_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (now : U64) (normalized : callNow now = now) (aged : q.aged = s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hwh : Whole4 (wire p.val)) (hclean : Clean4 (wire p.val))
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hloc_d : IsLocal4 e4 h.destination)
    (hhl : h.header_len.val = v4HeaderLen (wire p.val))
    (htl : h.total_len.val = v4TotalLength (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val)) (hdst : h.destination.val = v4Dst (wire p.val))
    (hpr : h.protocol.val = v4Protocol (wire p.val)) (icmp : h.protocol = 1#u8)
    (hmean_ex : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val))
    (h8 : 8 ≤ (payload4 (wire p.val)).length) (hcv : ChecksumVerifies (payload4 (wire p.val)))
    (ht8 : byteAt (payload4 (wire p.val)) 0 = 8) (hc0 : byteAt (payload4 (wire p.val)) 1 = 0) :
    let t := max now.val s.host.now.val
    ∃ host state pre host',
      RoutedArrivalSettlePost c e4 e6 r4 r6 g4 g6 s q now host state pre ∧
      v4.deliver (ipMem R MB) s.host now h { cast := .Ours, link := link } p = ok (.Done, host') ∧
      ((host' = host ∧ LeftOwed (ipMem R MB) s.host now) ∨
        ∃ sg action owe,
          (∀ gw, sg = some gw → ∃ dst,
            LongestPrefixRoute4 (r4.map toSpecRoute4) dst t (some gw.bv)) ∧
          Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) ipChoices state
            (.icmp4 t (wire p.val) (castOf link) .none action owe) { state with owed := state.owed ++ owe } ∧
          host'.now.val = t ∧
          IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } { state with owed := state.owed ++ owe }) := by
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
      (if s.host.icmp.len > 0#usize then do
        let host ← Host.settle_owed mem s.host now
        if host.icmp.len > 0#usize then ok (.Done, host) else echoK host
      else echoK s.host) := by
    unfold v4.deliver v4.icmp
    simp only [hicmp_n, icmp, ↓reduceIte, taken, bind_ok, hmsg_op, hcsum_op, sumZero, notShort,
      decide_false, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, hkind_op, hcode_op, kindEq, codeEq,
      decide_true, Bool.true_and]
    rfl
  obtain ⟨host, state, pre, settled⟩ := native_settle_owed_for_routed_arrival hinv now normalized aged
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
    exact echo_bind settledRun (ite_eq_left left)
  · have hzero : host.icmp.len.val = 0 := by
      change ¬ 0 < host.icmp.len.val at left
      omega
    obtain ⟨eff, host1, ticks, clock, effVal, _, _, _, _, ring, redirect, beforeEcho⟩ :=
      native_routed_tick_and_set_now4 settled.inv now
    have atTime : host1.now.val = t := by
      have lower := settled.clock_ge
      have upper := settled.clock_le
      rw [clock, effVal, normalizedVal]
      change max now.val host.now.val = max now.val s.host.now.val
      omega
    have noStale' : r4 = [] ∨ NoStaleRoute4 (redirOf host1) state.paths := by
      rw [redirect]; exact noStale
    obtain ⟨d, meaning, payload⟩ := hmean_ex
    obtain ⟨host', replied⟩ := native_v4_echo_routed beforeEcho noStale' h { identifier := idU, sequence := sqU } p
      (wire p.val) rfl hwf hwh hclean (taken_source_route_allowed taken) hp1v (castOf link) haddr hloc_d
      hhl htl hsrc hdst d meaning payload h8 hcv ht8 hc0 hmean_echo t
    rcases replied.outcome with ⟨full, _⟩ | ⟨action, owe, sg, selected, answer, nextInv⟩
    · have countPos := settled.inv.owed.count_pos
      change 0 < host.icmp.count.val at countPos
      change host1.icmp.len.val = host1.icmp.count.val at full
      rw [ring, hzero] at full
      exact (Nat.ne_of_gt countPos full.symm).elim
    have echoRun : echoK host = ok (.Done, host') := by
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
      dsimp only [echoK]
      rw [assoc, ticks, bind_tc_ok]
      simp only [hi2, hi3, hi5, hi6, lift, bind_ok]
      change (do let finish ← v4.echo mem host1 h { identifier := idU, sequence := sqU } p; ok (layer.Arrival.Done, finish)) = _
      rw [replied.run, bind_tc_ok]
    have run : v4.deliver mem s.host now h { cast := .Ours, link := link } p = ok (.Done, host') := by
      rw [deliveryPrefix]
      by_cases start : 0#usize < s.host.icmp.len
      · rw [ite_eq_left start]
        exact echo_bind settledRun ((ite_eq_right left).trans echoRun)
      · have noEvents : pre = [] := by
          by_contra nonempty
          have := settled.dropped nonempty
          change ¬ 0 < s.host.icmp.len.val at start
          omega
        simp only [start, ↓reduceIte]
        rw [← (settled.unchanged noEvents).1]
        exact echoRun
    have recv : RecvIcmp4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none)
        (wire p.val) (castOf link) .none := by
      refine RecvIcmp4QuotedFields.none_of fun quoted => ?_
      have quote := quoted.error_quote
      rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at quote
      cases quote
    refine ⟨host, state, pre, host', settled, run, Or.inr ⟨sg, action, owe, ?_, ?_, ?_, nextInv⟩⟩
    · intro gw isGateway
      change ∃ dst, LongestPrefixRoute4 (r4.map toSpecRoute4) dst t (some gw.bv)
      rw [← atTime]
      exact selected gw isGateway
    · exact StepIcmp4Facts.step (paths := state.paths) (owed' := state.owed) {
        icmp_protocol := hp1v
        accepted := ⟨⟨hwf, hwh, haddr, hclean⟩, taken_source_route_allowed taken⟩
        recv_icmp := recv
        answer := answer
        rerouted := rerouted_refl _ _ _
        state_eq := by simp [RfcFormIpReading.ipHostChoices] }
    · exact (congrArg (fun time : U64 => time.val) replied.now_kept).trans atTime

private theorem echoLatestOfTimed {E B U W D : Type} {r : Machines.Rfc E B U W D}
    {es : List E} {t : Nat} (atTime : ∀ ev ∈ es, r.time ev = some t) :
    r.latest es = if es = [] then 0 else t := by
  induction es with
  | nil => simp [Machines.Rfc.latest]
  | cons ev es ih =>
    simp only [Machines.Rfc.latest, atTime ev (List.mem_cons_self), ih (fun x hx =>
      atTime x (List.mem_cons_of_mem _ hx)), List.cons_ne_nil, ↓reduceIte, Option.getD_some]
    split <;> omega

private theorem echoReasmOfSilentRun {cfg : HostConfig} {start endState : Whole.State} {es : List Whole.Ev}
    (run : Machines.Rfc.Runs (· = start) (Whole.Step cfg ipChoices) es endState)
    (preserves : ∀ ev ∈ es, ∀ {q q'}, Whole.Step cfg ipChoices q ev q' → q'.reasm = q.reasm) :
    endState.reasm = start.reasm := by
  induction run with
  | nil same => rw [same]
  | snoc prior step ih =>
    exact (preserves _ (List.mem_append_right _ (by simp)) step).trans
      (ih (fun ev mem => preserves ev (List.mem_append_left _ mem)))

private theorem echoNormalRuns
    {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {st : IpEvolvedState} {es : List Whole.Ev} {q' : Whole.State}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hRuns : Machines.Rfc.Runs (· = st.q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q')
    (hNr : ∀ e ∈ es, ¬ e.Reconfig) :
    Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) (es.map (fun e => .evolved (.normal e))) { st with q := q' } := by
  induction hRuns with
  | nil hi => subst hi; exact .nil rfl
  | @snoc pre q0 q1 e hpre hs ih =>
    have hnr_pre : ∀ x ∈ pre, ¬ x.Reconfig := fun x hx => hNr x (List.mem_append_left _ hx)
    have hnr_e : ¬ e.Reconfig := hNr e (List.mem_append_right _ (by simp))
    have hsix : q0.six = st.q.six := by
      clear ih hs hnr_e hNr
      induction hpre with
      | nil hi => subst hi; rfl
      | snoc _ hs0 ih0 =>
        rw [Whole.step_six hs0]; exact ih0 (fun x hx => hnr_pre x (List.mem_append_left _ hx))
    have hHost0 : ({ st with q := q0 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [hsix]; exact hHost
    rw [List.map_append, List.map_singleton]
    exact (ih hnr_pre).snoc ⟨q1, (Whole.hostStep_iff hnr_e).2 (by
      change Whole.Step (({ st with q := q0 } : IpEvolvedState).hostConfig c₀) ipChoices q0 e q1
      rw [hHost0]; exact hs), rfl⟩

/-- Whole addressed local IPv4 Echo Request through the actual native arrival and routed RFC relation. -/
theorem ipNativeRoutedAt_arrive_v4_echo
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (admittedClock : s.host.now.val ≤ callTime now)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (localDest : ∃ e ∈ e4, e.address.val = v4Dst (wire p.val))
    (unicast : link ≠ .Broadcast)
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (echo : byteAt (payload4 (wire p.val)) 0 = 8) (code : byteAt (payload4 (wire p.val)) 1 = 0) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := r.clock l now
  let b := fictionet_interface_packets.ToIp.Packet (.Ipv4 p link)
  let cfg := hostOf c e4 e6 st.groups4 st.groups6
  have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have time : t = max (callNow now).val s.host.now.val := by
    simp only [t, r, Machines.Rfc.clock, atSt.now_eq, callNow_val, callTime]
  have clockLe : s.host.now.val ≤ t := by rw [time]; exact Nat.le_max_right _ _
  have initRuns {es endState} (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeRoutedStep c₀) (l ++ es) endState) :
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) endState :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  have finalize {hostF qF es xs}
      (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
        (l ++ es) { st with q := qF })
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := hostF } qF)
      (reasmEq : qF.reasm = st.q.reasm) (clean : IpNativeStaticRoutes6Clean r6 qF.paths)
      (kept : Kept r RfcFormIpReading.ipReading (l ++ es) (h ++ xs))
      (nowEq : hostF.now.val = r.latest (l ++ es)) (ageEq : qF.aged = hostF.now.val)
      (atTime : r.At t es) :
      IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor { s with host := hostF } (l ++ es) (h ++ xs) ∧
      OnTime r l es t t := by
    refine ⟨⟨c, e4, e6, r4, r6, { st with q := qF }, {
      atSt with runs := runs, inv := inv, now_eq := nowEq, kept := kept, clean6 := clean,
                aged := ageEq, v6_entries := by change IpLayerV6.ReasmV6Inv cfg qF.reasm; rw [reasmEq]; exact atSt.v6_entries }⟩, ?_⟩
    exact ipNativeRouted_onTime_of_runs atSt.runsInit (fun k value mem _ => atSt.inv.sound k value mem)
      (initRuns runs) inv.heldNone (fun f hf => by rw [← mtu]; exact inv.owedWire f hf) atTime
  obtain ⟨parsed, taken, decoded⟩ := ok_of_spec (taken_ingress_spec p)
  cases parsed with
  | none => exact ipNativeRoutedAt_arrive_v4_malformed now p link atSt taken
  | some header =>
    have info := decoded.1
    let c1280 : Config := { c with mtu := 1280#usize }
    have cfg1280 : ConfigOk c1280 e4 e6 st.groups4 st.groups6 := atSt.inv.cfgOk.toConfigOkWithMtu1280
    obtain ⟨addresses, read, bound, same⟩ := atSt.inv.addr4
    obtain ⟨cast, classRun, castEq⟩ := ok_of_spec
      (addressed4_spec (ipMem R MB) c1280 e4 e6 st.groups4 st.groups6 cfg1280 s.host
        addresses read bound same atSt.inv.groups4Len atSt.inv.groups4Take
        (by rw [atSt.inv.cfgEq]; exact atSt.inv.anyIpOff) (by rw [atSt.inv.cfgEq])
        header.source header.destination link)
    have castSpec := addressed4_iff_spec c1280 e4 e6 st.groups4 st.groups6 cfg1280
      (wire p.val) info.well_formed.1 header.source header.destination info.source_eq info.destination_eq link
    rw [← castEq] at castSpec
    have addressMtu := hostOf_with_mtu_addressed4 c 1280#usize e4 e6 st.groups4 st.groups6 (wire p.val) (castOf link)
    have localHeader : IsLocal4 e4 header.destination := by unfold IsLocal4; rw [info.destination_eq]; exact localDest
    have castOurs : cast = .Ours := castSpec.2.1.mpr ⟨addressMtu.mpr addressed, localHeader, unicast⟩
    have noFrag : (header.more_fragments || (header.fragment_offset != 0#u16)) = false := by
      have noneMore := info.more_fragments_eq.trans whole.1
      have zero : header.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (info.fragment_offset_eq.trans whole.2)
      simp [noneMore, zero]
    obtain ⟨host, state, pre, host', settled, delivery, result⟩ :=
      native_v4_deliver_echo_routed atSt.inv noStale (callNow now) (callNow_callNow now) atSt.aged
        link p header taken info.well_formed whole info.clean addressed localHeader
        info.header_len_eq info.total_len_eq info.source_eq info.destination_eq info.protocol_eq
        (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp)) info.meaning length valid echo code
    have run : (ipTakes R MB).arrive s now b = ok (.Done, { s with host := host' }) := by
      dsimp only [ipTakes, b]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      dsimp only
      unfold v4.arrive
      rw [taken, bind_ok]
      dsimp only
      rw [classRun, bind_ok, castOurs]
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, v4.is_fragment, noFrag, delivery]
      rfl
    refine ⟨.Done, _, run, trivial, ?_⟩
    let preE := pre.map (fun e => IpNativeRoutedEv.evolved (.normal e))
    have nativePre := echoNormalRuns atSt.hostConfig_eq settled.runs settled.ordinary
    have reasmPre : state.reasm = st.q.reasm := by
      refine echoReasmOfSilentRun settled.runs ?_
      intro ev member before after step
      rcases settled.eventsShape with none | ⟨_, _, drops, _, shape⟩
      · rw [none] at member
        cases member
      · rw [shape] at member
        rcases List.mem_cons.mp member with rfl | drop
        · rw [step.2.2]
        · obtain ⟨frame, _, rfl⟩ := List.mem_map.mp drop
          obtain ⟨rest, _, _, _, eq⟩ := step
          rw [eq]
    have runsPre := IpLayerTop.runs_append_list atSt.runs nativePre
    have timePre : ∀ ev ∈ preE, r.time ev = some t := by
      intro ev mem
      obtain ⟨base, inBase, rfl⟩ := List.mem_map.mp mem
      rw [time]
      exact settled.timed base inBase
    have atPre : r.At t preE := fun ev mem te ht => Option.some.inj (ht.symm.trans (timePre ev mem))
    have cfgEq : ({ st with q := state } : IpEvolvedState).hostConfig c₀ = cfg := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [settled.keepsSix]
      exact atSt.hostConfig_eq
    have silent : ∀ e ∈ preE, ipNativeRoutedBelow c₀ e = [] ∧ ipNativeRoutedAbove c₀ e = [] ∧
        ipNativeRoutedUp c₀ e = [] ∧ ipNativeRoutedDown c₀ e = [] := by
      intro e mem
      obtain ⟨ev, inBase, rfl⟩ := List.mem_map.mp mem
      rcases settled.eventsShape with none | ⟨_, _, drops, _, shape⟩
      · rw [none] at inBase
        cases inBase
      · rw [shape] at inBase
        rcases List.mem_cons.mp inBase with rfl | rest
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨frame, _, rfl⟩ := List.mem_map.mp rest
          exact ⟨rfl, rfl, rfl, rfl⟩
    have belowPre : preE.flatMap (ipNativeRoutedBelow c₀) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).1
    have abovePre : preE.flatMap (ipNativeRoutedAbove c₀) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.1
    have upPre : preE.flatMap (ipNativeRoutedUp c₀) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.2.1
    have downPre : preE.flatMap (ipNativeRoutedDown c₀) = [] :=
      List.flatMap_eq_nil_iff.mpr fun e mem => (silent e mem).2.2.2
    rcases result with ⟨sameHost, left⟩ | ⟨sg, action, owe, selected, received, clock, inv⟩
    · subst host'
      have kept : Kept r RfcFormIpReading.ipReading (l ++ preE) (h ++ [.offered b]) := by
        refine kept_native_routed_append (initRuns runsPre) atSt.kept ?_ ?_ ?_ ?_
        · simp [belowPre, tookBelow]
        · simp [abovePre, tookAbove]
        · rw [upPre]; exact .nil
        · rw [downPre]; exact .nil
      have latest : host.now.val = r.latest (l ++ preE) := by
        rw [IpLayerTop.latest_append, echoLatestOfTimed timePre, ← atSt.now_eq]
        by_cases empty : pre = []
        · have noPre : preE = [] := by simp [preE, empty]
          rw [ite_eq_left noPre, Nat.max_zero, (settled.unchanged empty).1]
        · have nonempty : preE ≠ [] := by simpa [preE]
          rw [ite_eq_right nonempty, settled.advanced empty, ← time, Nat.max_eq_right clockLe]
      obtain ⟨related, onTime⟩ :=
        finalize runsPre settled.inv reasmPre (atSt.clean6.of_same_routes settled.keepsRoutes) kept latest settled.aged atPre
      exact Or.inr ⟨rfl, ipNativeRoutedAt_waiting_of_leftOwed now atSt noStale admittedClock left, (fun _ _ => icmp), preE, related, atPre, onTime⟩
    · let q1 := { state with owed := state.owed ++ owe }
      let recv := Whole.Ev.icmp4 t (wire p.val) (castOf link) .none action owe
      let ev := IpNativeRoutedEv.evolved (.routed recv t sg none)
      have ranIcmp : IpNativeRoutedStep c₀ { st with q := state } ev { st with q := q1 } := by
        refine ⟨by simp [recv, Whole.Ev.Reconfig], Or.inr rfl, ?_, ?_, q1, ?_, rfl⟩
        · intro gw isGateway
          rw [atSt.routes4Eq, time]
          exact selected gw isGateway
        · intro gw impossible
          cases impossible
        · change Whole.Step (hostConfigWithStatic ({ st with q := state }.hostConfig c₀) sg none)
            ipChoices state recv q1
          rw [cfgEq]
          change Whole.Step (hostConfigWithStatic cfg sg none) ipChoices state (.icmp4 t (wire p.val) (castOf link) .none action owe) q1
          rw [time]
          exact received
      have clockT : host'.now.val = t := clock.trans time.symm
      obtain ⟨k4, k6, qa, ageStep, agedInv, ageShape⟩ :=
        inv.age_step t (by rw [settled.aged]; exact settled.clock_le.trans (Nat.le_of_eq time.symm)) (by rw [clockT])
      let age := IpNativeRoutedEv.evolved (.normal (.age t k4 k6))
      let es := preE ++ [ev, age]
      have ageCfg : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = cfg := cfgEq
      have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
          (l ++ es) { st with q := qa } := by
        rw [show l ++ es = ((l ++ preE) ++ [ev]) ++ [age] by simp [es, List.append_assoc]]
        refine .snoc (.snoc runsPre ranIcmp) ⟨qa, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
        change Whole.Step ({ st with q := q1 }.hostConfig c₀) ipChoices q1 (.age t k4 k6) qa
        rw [ageCfg]
        exact ageStep
      have timeAll : ∀ x ∈ es, r.time x = some t := by
        intro x mem
        rcases List.mem_append.mp mem with before | after
        · exact timePre x before
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at after
          rcases after with rfl | rfl <;> rfl
      have atAll : r.At t es := fun x mem te ht => Option.some.inj (ht.symm.trans (timeAll x mem))
      have kept : Kept r RfcFormIpReading.ipReading (l ++ es) (h ++ [.below b]) := by
        refine kept_native_routed_append (initRuns runs) atSt.kept ?_ ?_ ?_ ?_
        · simp [es, ev, age, recv, ipNativeRoutedBelow, ipEvolvedBelow, belowPre, b, tookBelow, RfcFormIpReading.ipReading, Whole.whole,
            Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev]
        · simp [es, ev, age, recv, ipNativeRoutedAbove, ipEvolvedAbove, abovePre, tookAbove, Whole.whole, Machines.Rfc.ofSteps]
        · rw [show es.flatMap (ipNativeRoutedUp c₀) = [] by
              simp [es, ev, age, recv, ipNativeRoutedUp, ipEvolvedUp, upPre, Whole.whole, Machines.Rfc.ofSteps]]
          exact .nil
        · rw [show es.flatMap (ipNativeRoutedDown c₀) = [] by
              simp [es, ev, age, recv, ipNativeRoutedDown, ipEvolvedDown, downPre, Whole.whole, Machines.Rfc.ofSteps]]
          exact .nil
      have latest : host'.now.val = r.latest (l ++ es) := by
        have nonempty : es ≠ [] := by simp [es]
        rw [clockT, IpLayerTop.latest_append, echoLatestOfTimed timeAll, ite_eq_right nonempty, ← atSt.now_eq,
          Nat.max_eq_right clockLe]
      have reasmEq : qa.reasm = st.q.reasm := by rw [ageShape]; exact reasmPre
      have cleanAfter : IpNativeStaticRoutes6Clean r6 qa.paths :=
        atSt.clean6.of_same_routes (by rw [ageShape]; exact settled.keepsRoutes)
      obtain ⟨related, onTime⟩ := finalize runs agedInv reasmEq cleanAfter kept latest (by rw [ageShape, clockT]) atAll
      exact Or.inl ⟨es, fun _ => related, atAll, onTime, (fun impossible => by cases impossible),
        (fun _ impossible => by cases impossible)⟩

end StackGlue.Poll
