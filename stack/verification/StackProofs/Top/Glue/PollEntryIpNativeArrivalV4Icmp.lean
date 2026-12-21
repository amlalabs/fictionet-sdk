import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtu
import StackProofs.Top.Glue.PollEntryIpNativeRefusedV4LowMtu
import IpLayer.Lemmas.V4.Deliver.Answer4OfErrorKind
import IpLayer.Lemmas.V4.Deliver.V4DeliverAnswers

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem arrival_bind {α β : Type} {x : Result α} {a : α}
    {f : α → Result β} {r : Result β} (run : x = ok a) (rest : f a = r) :
    (do let value ← x; f value) = r := by
  rw [run, bind_ok, rest]

private theorem native_set_now_preserves_icmp_redir {h h' : StackHost R MB} {now : U64}
    (hs : Host.set_now (StackEffect.Tx.ipMem R MB) h now = ok h') :
    h'.icmp = h.icmp ∧ redirOf h' = redirOf h ∧ h'.redirect4_set = h.redirect4_set := by
  unfold Host.set_now at hs; rw [call_time_eq, bind_ok] at hs
  split_ifs at hs <;> (simp only [bind_ok] at hs; have := Result.ok_injective hs; subst this; exact ⟨rfl, rfl, rfl⟩)

theorem native_tick_and_set_now4
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ eff h',
      (do
        let (now1, h1) ← Host.tick (StackEffect.Tx.ipMem R MB) s.host now
        if h1.routes4_len != 0#usize then Host.set_now (StackEffect.Tx.ipMem R MB) h1 now1
        else ok h1) = ok h' ∧
      h'.now = eff ∧ eff.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      eff.val < U64.max ∧ s.host.now.val ≤ eff.val ∧
      h'.limit = s.host.limit ∧ h'.config = s.host.config ∧
      h'.icmp = s.host.icmp ∧ redirOf h' = redirOf s.host ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  obtain ⟨eff, h1, htick⟩ := host_tick_val (StackEffect.Tx.ipMem R MB) s.host now
  have hh1 := htick.host_eq; subst hh1
  have heff_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val := by
    rw [htick.eff_val]; exact Nat.max_comm _ _
  have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val]; exact Nat.le_max_right _ _
  have heff_lt : eff.val < U64.max := by have := hinv.nowBelowMax; omega
  have hinv1 := hinv.with_now heff_ge heff_lt
  by_cases hr4 : s.host.routes4_len = 0#usize
  · refine ⟨eff, { s.host with now := eff }, ?_, rfl, heff_val, heff_lt, heff_ge, rfl, rfl, rfl, rfl, hinv1⟩
    rw [htick.run, bind_ok]; change (if s.host.routes4_len != 0#usize then _ else _) = _; simp [hr4]
  · have hct_eff : callNow eff = eff := by apply UScalar.eq_of_val_eq; rw [callNow_val]; omega
    obtain ⟨h2, hset, hnow2, hlim2, _, hinv2⟩ := hinv1.with_set_now eff (by rw [hct_eff])
    obtain ⟨hicmp2, hred2, _⟩ := native_set_now_preserves_icmp_redir hset
    refine ⟨eff, h2, ?_, hnow2.trans hct_eff, heff_val, heff_lt, heff_ge, hlim2,
      by rw [hinv2.cfgEq, hinv.cfgEq], hicmp2, hred2, hinv2⟩
    rw [htick.run, bind_ok]; change (if s.host.routes4_len != 0#usize then _ else _) = _
    have hne : (s.host.routes4_len != 0#usize) = true := by simpa using hr4
    simp only [hne, ↓reduceIte]; exact hset

/-- Whole IPv4 ICMP delivery when the message takes neither the Echo Reply
nor the Redirect handler. This includes malformed messages, discarded Echo
Requests and quoted errors, with the exact receive step and native clock. -/
theorem native_v4_deliver_icmp_without_echo_or_redirect
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (low : c.mtu.val < 576)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (hot : v4.taken_ingress p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hclean : Clean4 (wire p.val)) (hwh : Whole4 (wire p.val))
    (hmean_ex : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val))
    (htl : h.total_len.val = v4TotalLength (wire p.val))
    (httl : h.ttl.val = v4Ttl (wire p.val))
    (hpr : h.protocol.val = v4Protocol (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val))
    (hdst : h.destination.val = v4Dst (wire p.val))
    (hcast_ne : cast ≠ .Not) (hcast_acq : cast ≠ .Acquiring)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (hbc : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination)
    (hmc : cast = .Multicast ↔ V4MulticastArrival c e4 e6 g4 g6 link p h)
    (icmp : h.protocol = 1#u8) (time : t = max (callTime now) s.host.now.val)
    (quiet : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
      byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧
      ¬ (byteAt (payload4 (wire p.val)) 0 = 8 ∧ byteAt (payload4 (wire p.val)) 1 = 0 ∧ cast = .Ours)) :
    ∃ a h', ∃ (out : FictionetSpec.Ip.Host.Upward), ∃ (act : Icmp4Action),
      v4.deliver (ipMem R MB) s.host now h { cast := cast, link := link } p = ok (a, h') ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.icmp4 t (wire p.val) (castOf link) out act []) q ∧
      h'.now.val = t ∧ IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q ∧
      ((a = .Done ∧ out = .none) ∨
        ∃ u, a = .Up u ∧ ReadUp4 u (.upward out) ∧
          ∃ pr err, u = .Upward (.Error pr err)) := by
  let mem := StackEffect.Tx.ipMem R MB

  have hacc : Accepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := ⟨hwf, hwh, haddr, hclean⟩
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  have hp1 := icmp
  have hp1v : v4Protocol (wire p.val) = 1 := by rw [← hpr, hp1]; rfl
  obtain ⟨eff, host1, htick_set, hnow1_eq, heff_val, _, _, _, _, _, _, hinv1⟩ :=
    native_tick_and_set_now4 hinv now
  have hnow1_max : host1.now.val = t := by
    rw [hnow1_eq, heff_val, time]
    rfl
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
  have htick_assoc : ∀ {β : Type} (hx : StackHost R MB) (f : StackHost R MB → Result β),
      (do let (now1, host1') ← Host.tick mem hx now
          let host2 ← if host1'.routes4_len != 0#usize then Host.set_now mem host1' now1 else ok host1'
          f host2) =
      ((do let (now1, host1') ← Host.tick mem hx now
           if host1'.routes4_len != 0#usize then Host.set_now mem host1' now1 else ok host1') >>= f) := by
    intro β hx f; obtain ⟨_, _, htp⟩ := host_tick_val mem hx now; rw [htp.run, bind_ok, bind_ok]; rfl
  have htick_bind : ∀ {β : Type} (f : StackHost R MB → Result β),
      (do let (now1, host1') ← Host.tick mem s.host now
          let host2 ← if host1'.routes4_len != 0#usize then Host.set_now mem host1' now1 else ok host1'
          f host2) = f host1 := fun f => by rw [htick_assoc s.host f, htick_set, bind_tc_ok]
  have htick_done :
      (do let (now1, host1') ← Host.tick mem s.host now
          if host1'.routes4_len != 0#usize then do
            let host2 ← Host.set_now mem host1' now1
            ok (fictionet_core.layer.Arrival.Done, host2)
          else ok (fictionet_core.layer.Arrival.Done, host1')) =
      (ok (.Done, host1) : Result (fictionet_core.layer.Arrival
        (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_packets.Taken × StackHost R MB)) := by
    have ht := htick_set; obtain ⟨eff0, h10, htp⟩ := host_tick_val mem s.host now
    rw [htp.run, bind_ok] at ht ⊢
    change (if h10.routes4_len != 0#usize then Host.set_now mem h10 eff0 else ok h10) = ok host1 at ht
    change (if h10.routes4_len != 0#usize then do
        let h2 ← Host.set_now mem h10 eff0; ok (fictionet_core.layer.Arrival.Done, h2)
      else ok (fictionet_core.layer.Arrival.Done, h10)) = _
    by_cases hr : (h10.routes4_len != 0#usize) = true
    · simp only [hr, ↓reduceIte] at ht ⊢; rw [ht, bind_ok]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at ht ⊢; rw [Result.ok_injective ht]
  have bind_congr : ∀ {α β : Type} (x : Result α) (f g : α → Result β),
      (∀ a, f a = g a) → (do let y ← x; f y) = (do let y ← x; g y) :=
    fun _ _ _ hf => by rw [funext hf]; rfl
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
  let redirK : StackHost R MB → Result (fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken × StackHost R MB) := fun hx => do
    let (now1, host2) ← Host.tick mem hx now
    let host3 ← if host2.routes4_len != 0#usize then Host.set_now mem host2 now1 else ok host2
    let host4 ← v4.handle_redirect mem host3 h.source msg
    ok (fictionet_core.layer.Arrival.Done, host4)
  have hdeliv_prefix : v4.deliver mem s.host now h { cast := cast, link := link } p =
      (if (Slice.len msg < 8#usize) || (csum != 0#u16) then ok (fictionet_core.layer.Arrival.Done, host1)
       else do
         let kind ← Slice.index_usize msg 0#usize
         let code ← Slice.index_usize msg 1#usize
         if kind = 8#u8 then do
           let b ← match cast with
             | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false | .Not => ok false | .Acquiring => ok false
           if (code = 0#u8) && b then
             if s.host.icmp.len >= s.host.icmp.count then do
               let hs ← Host.settle_owed mem s.host now
               if hs.icmp.len >= hs.icmp.count then ok (fictionet_core.layer.Arrival.Done, hs) else echoK hs
             else echoK s.host
           else ok (fictionet_core.layer.Arrival.Done, host1)
         else if kind = 5#u8 then
           if s.host.icmp.len > 0#usize then do
             let hs ← Host.settle_owed mem s.host now
             if hs.icmp.len > 0#usize then ok (fictionet_core.layer.Arrival.Done, hs) else redirK hs
           else redirK s.host
         else
           if ((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8) then ok (fictionet_core.layer.Arrival.Done, host1)
           else do
             let o1 ← v4.quoted mem host1 h { cast := cast, link := link } p
             match o1 with
             | none => ok (fictionet_core.layer.Arrival.Done, host1)
             | some e => ok (fictionet_core.layer.Arrival.Up e, host1)) := by
    unfold v4.deliver v4.icmp
    simp only [hicmp_n, hp1, ↓reduceIte, hot, bind_ok, hmsg_op, hcsum_op]
    by_cases hbad0 : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
    · simp only [hbad0, ↓reduceIte]; exact htick_done
    · simp only [hbad0, Bool.false_eq_true, ↓reduceIte]
      refine bind_congr _ _ _ fun kind => bind_congr _ _ _ fun code => ?_
      by_cases hk80 : kind = 8#u8
      · simp only [hk80, ↓reduceIte]
        refine bind_congr _ _ _ fun b => ?_
        by_cases hcb0 : ((code = 0#u8) && b) = true
        · simp only [hcb0, ↓reduceIte]; rfl
        · simp only [hcb0, Bool.false_eq_true, ↓reduceIte]; exact htick_done
      · simp only [hk80, ↓reduceIte]
        by_cases hk50 : kind = 5#u8
        · simp only [hk50, ↓reduceIte]; rfl
        · simp only [hk50, ↓reduceIte]; exact htick_bind _
  let w := wire p.val
  let cfg := hostOf c e4 e6 g4 g6
  have allowed := taken_source_route_allowed hot
  have receives (out : FictionetSpec.Ip.Host.Upward) (act : Icmp4Action)
      (recv : RecvIcmp4 cfg w (castOf link) out)
      (answer : Answer4 cfg ipChoices t q.paths w (castOf link) act [] q.paths) :
      Whole.Step cfg ipChoices q (.icmp4 t w (castOf link) out act []) q :=
    StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
      icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := recv
      answer := answer, rerouted := rerouted_refl _ _ _
      state_eq := by cases q; simp [RfcFormIpReading.ipHostChoices] }
  by_cases hbad : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
  · have hnia : ¬ IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := by
      intro hia; obtain ⟨hcv, h8, _⟩ := hia.2.2 none; unfold control4 at hcv h8; rw [hmsg_wlen] at h8
      have hlt8_f : ¬ (Slice.len msg < 8#usize) := by change ¬ (msg.length < 8); omega
      have hcs0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
      simp [hlt8_f, hcs0] at hbad
    exact ⟨.Done, host1, .none, .discard, by rw [hdeliv_prefix, hbad]; simp only [↓reduceIte],
      receives .none .discard (fun accepted => hnia accepted.left)
        ⟨fun accepted => absurd accepted hnia, fun _ => ⟨rfl, rfl, rfl⟩⟩,
      hnow1_max, hinv1, Or.inl ⟨rfl, rfl⟩⟩
  · have hbad_f' : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = false := Bool.eq_false_iff.mpr hbad
    have hbad_f := hbad_f'
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hbad_f
    have h8m : 8 ≤ msg.length := by have : ¬ (msg.length < 8) := hbad_f.1; omega
    have h8 : 8 ≤ (payload4 (wire p.val)).length := by omega
    have hcv : ChecksumVerifies (payload4 (wire p.val)) := hcsum_cv.mp (by rw [hbad_f.2]; rfl)
    obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
    obtain ⟨code, hcode_op, hcode_eq⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
    have hbt0 : byteAt (payload4 (wire p.val)) 0 = kind.val := by
      rw [← hmsg_w, hkind_eq]; unfold byteAt wire
      simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
    have hbt1 : byteAt (payload4 (wire p.val)) 1 = code.val := by
      rw [← hmsg_w, hcode_eq]; unfold byteAt wire
      simp [List.getElem?_eq_getElem (show 1 < msg.val.length by simpa [Slice.length] using (show 1 < msg.length by omega))]
    obtain ⟨d_m, hdm, hdm_pay⟩ := hmean_ex
    obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ := specDest_choice c e4 e6 g4 g6 (wire p.val) hwf.1 (castOf link) haddr d_m hdm
    by_cases hk8 : kind = 8#u8
    · have ht8 : byteAt (payload4 (wire p.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
      have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
        refine RecvIcmp4QuotedFields.none_of fun hq => ?_
        have heq4 := hq.error_quote
        rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
      have hcond8 : ¬ (code = 0#u8 ∧ cast = .Ours) := by
        intro accepted
        apply (quiet hcv h8).2
        exact ⟨ht8, by rw [hbt1, accepted.1]; rfl, accepted.2⟩
      have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) := by
        rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hkind_op, bind_ok, hcode_op, bind_ok]
        cases hcc : cast with
        | Not => exact absurd hcc hcast_ne
        | Acquiring => exact absurd hcc hcast_acq
        | Broadcast | Multicast => simp [hk8]
        | Ours => have hcne : code ≠ 0#u8 := fun e => hcond8 ⟨e, hcc⟩; simp [hk8, hcne]
      have hans := answer4_echo_discard c e4 e6 g4 g6 q t link p h cast hdst hcast_ne hcast_acq hbc hmc
        code hbt1 h8 d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c ht8 hcond8
      exact ⟨.Done, host1, .none, .discard, hdeliv_ok, receives .none .discard hri_none hans,
        hnow1_max, hinv1, Or.inl ⟨rfl, rfl⟩⟩
    · have hk5 : kind ≠ 5#u8 := by
        intro isRedirect
        apply (quiet hcv h8).1
        rw [hbt0, isRedirect]
        rfl
      by_cases hkerr : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
      · have htk : byteAt (payload4 (wire p.val)) 0 = 3 ∨ byteAt (payload4 (wire p.val)) 0 = 11 ∨ byteAt (payload4 (wire p.val)) 0 = 12 := by
          rcases hkerr with e | e | e <;> [left; (right; left); (right; right)] <;> rw [hbt0, e] <;> rfl
        have hcond_f : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = false := by
          rcases hkerr with rfl | rfl | rfl <;> decide
        have heq4_some : errorQuote4 (icmp4Message (payload4 (wire p.val))) = some ((payload4 (wire p.val)).drop 8) := by
          unfold icmp4Message errorQuote4; rcases htk with h | h | h <;> simp [h]
        obtain ⟨act, hans⟩ := answer4_of_error_kind c e4 e6 g4 g6 t q.paths (wire p.val) (castOf link)
          d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c h8 htk
        obtain ⟨s4_1, hs4_1, hs4le_1, hs4eq_1⟩ := hinv1.addr4
        obtain ⟨ou, hou, hq_out⟩ := ok_of_spec
          (quoted_spec mem { c with mtu := 576#usize } e4 e6 g4 g6 (hinv.cfgOk.liftConfigOk_576 low)
            host1 s4_1 hs4_1 hs4le_1 hs4eq_1 h
            { cast := cast, link := link } p (wire p.val) rfl hwf hhl htl httl hsrc hdst
            h8 hcast_ne haddr hours hbc)
        cases ou with
        | none =>
          have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
            refine RecvIcmp4QuotedFields.none_of fun hq => ?_
            have heq4 := hq.error_quote; have hqp0 := hq.quoted_protocol; have hup0 := hq.upper
            rw [heq4_some, Option.some.injEq] at heq4; rw [← heq4] at hqp0
            have hpr1 : hq.protocol = 1 := hq_out hq.protocol hqp0
            simp [hostOf, RfcFormIpReading.ipHostOf, hpr1] at hup0
          exact ⟨.Done, host1, .none, act, by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok]; simp only [hk8, ↓reduceIte, hk5, hcond_f, Bool.false_eq_true]
              change (do let out ← v4.quoted mem host1 h { cast := cast, link := link } p; match out with
                | none => ok (fictionet_core.layer.Arrival.Done, host1)
                | some e => ok (fictionet_core.layer.Arrival.Up e, host1)) = _; simp only [hou, bind_tc_ok],
          receives .none act hri_none hans, hnow1_max, hinv1, Or.inl ⟨rfl, rfl⟩⟩
        | some u =>
          obtain ⟨pr, spec_e, te, hqu⟩ := hq_out
          have hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := by
            refine ⟨hacc, hp1v, fun _ => ⟨hcv, h8, Or.inl ⟨?_, ?_⟩⟩⟩
            · change icmpError4 (byteAt (payload4 (wire p.val)) 0) = true; rcases htk with e | e | e <;> simp [icmpError4, e]
            · change byteAt (payload4 (wire p.val)) 0 ≠ 4; omega
          have hri_err : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)
              (.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))) :=
            RecvIcmp4ErrorFields.spec {
              accepted := hia, upper := by simp [hostOf, RfcFormIpReading.ipHostOf, hqu.not_icmp]
              quote := (payload4 (wire p.val)).drop 8, error_quote := heq4_some
              quoted_protocol := hqu.delivered, dest_spec := spec_e, spec_dest := hqu.spec_dest, error_eq := rfl }
          let out : FictionetSpec.Ip.Host.Upward := StackBoundary.Upward.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))
          refine ⟨.Up u, host1, out, act, by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok]; simp only [hk8, ↓reduceIte, hk5, hcond_f, Bool.false_eq_true]
              change (do let out ← v4.quoted mem host1 h { cast := cast, link := link } p; match out with
                | none => ok (fictionet_core.layer.Arrival.Done, host1)
                | some e => ok (fictionet_core.layer.Arrival.Up e, host1)) = _; simp only [hou, bind_tc_ok],
            receives out act hri_err hans, hnow1_max, hinv1, Or.inr ⟨u, rfl, hqu.read, ?_⟩⟩
          have readError := hqu.read
          cases u with
          | ProbeDue _ _ => exact False.elim readError
          | Upward value => cases value with
            | Transport _ _ => exact False.elim readError
            | Error pr err => exact ⟨pr, err, rfl⟩
      · have hne3 : kind ≠ 3#u8 := fun e => hkerr (Or.inl e)
        have hne11 : kind ≠ 11#u8 := fun e => hkerr (Or.inr (Or.inl e))
        have hne12 : kind ≠ 12#u8 := fun e => hkerr (Or.inr (Or.inr e))
        have hcond_t : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = true := by simp [hne3, hne11, hne12]
        have hne3v : byteAt (payload4 (wire p.val)) 0 ≠ 3 := fun e => hne3 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
        have hne5v : byteAt (payload4 (wire p.val)) 0 ≠ 5 := fun e => hk5 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
        have hne8v : byteAt (payload4 (wire p.val)) 0 ≠ 8 := fun e => hk8 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
        have hne11v : byteAt (payload4 (wire p.val)) 0 ≠ 11 := fun e => hne11 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
        have hne12v : byteAt (payload4 (wire p.val)) 0 ≠ 12 := fun e => hne12 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
        have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
          refine RecvIcmp4QuotedFields.none_of fun hq => ?_
          have heq4 := hq.error_quote; rw [errorQuote4_icmp4Message_ne _ hne3v hne11v hne12v] at heq4; cases heq4
        obtain ⟨act, hans⟩ := answer4_of_other_kind c e4 e6 g4 g6 q t link p h8 d_m hdm hdm_pay spec_c hspec_c
          hown_c hdst_c hne3v hne5v hne8v hne11v hne12v
        exact ⟨.Done, host1, .none, act, by
            rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hkind_op, bind_ok, hcode_op, bind_ok]; simp only [hk8, ↓reduceIte, hk5, hcond_t],
          receives .none act hri_none hans, hnow1_max, hinv1, Or.inl ⟨rfl, rfl⟩⟩

/-- Whole addressed IPv4 ICMP arrivals outside the active Echo Reply and Redirect
handlers retain the native receive, age and upper-layer callback history. -/
theorem ipNativeEvolvedAt_arrive_v4_icmp_without_echo_or_redirect_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (low : c₀.mtu.val < 576)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (quiet : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
      byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧
      ¬ (byteAt (payload4 (wire p.val)) 0 = 8 ∧ byteAt (payload4 (wire p.val)) 1 = 0 ∧
        (∃ e ∈ e4, e.address.val = v4Dst (wire p.val)) ∧ link ≠ .Broadcast))
    (plain4 : c.any_ip = false ∨ r4 = []) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨parsed, taken, info⟩ := ok_of_spec (taken_ingress_spec p)
  cases parsed with
  | none => exact ipNativeEvolvedAt_arrive_v4_malformed now p link atSt taken
  | some header =>
    obtain ⟨sE, qE, preN, entered, sEEq, atE, atN, clockN, _, _, _⟩ :=
      ipNativeEvolvedAt_v4_enter_at now atSt
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    let t := r.clock l now
    let cfg := hostOf c e4 e6 st.groups4 st.groups6
    let b := fictionet_interface_packets.ToIp.Packet (.Ipv4 p link)
    have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have lowC : c.mtu.val < 576 := by rwa [mtu]
    have cfg576 := atSt.inv.cfgOk.liftConfigOk_576 lowC
    have time : t = max (callTime now) sE.host.now.val := by
      show r.clock l now = _
      rw [← clockN]
      simp only [Machines.Rfc.clock, atE.now_eq]
    have clockLe : sE.host.now.val ≤ t := by rw [time]; exact Nat.le_max_right _ _
    have atN' : r.At t preN := atN
    obtain ⟨addresses, read, bound, same⟩ := atE.inv.addr4
    obtain ⟨wellFormed, clean, _, meaning, head, total, _, _, _, more, offset, ttl, protocol, src, dst⟩ :=
      info.1
    obtain ⟨cast, classRun, castEq⟩ := ok_of_spec
      (addressed4_none_taken (ipMem R MB) rfl cfg576 sE.host rfl atE.inv.cfgEq atE.inv.routes4Take plain4 atE.inv.addr4 atE.inv.addr6
        atE.inv.groups4Len atE.inv.groups4Take
        header.source header.destination link)
    have castSpec := addressed4_iff_spec { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6 cfg576
      (wire p.val) wellFormed.1 header.source header.destination src dst link
    rw [← castEq] at castSpec
    obtain ⟨nonNot, ours, broadcast, multicast⟩ := castSpec
    have addressMtu := hostOf_with_mtu_addressed4 c 576#usize e4 e6 st.groups4 st.groups6 (wire p.val) (castOf link)
    have ours' : cast = .Ours ↔ Addressed4 cfg (wire p.val) (castOf link) ∧
        IsLocal4 e4 header.destination ∧ link ≠ .Broadcast := by rw [← addressMtu]; exact ours
    have broadcast' : cast = .Broadcast ↔ Addressed4 cfg (wire p.val) (castOf link) ∧
        IsBcast4 e4 header.destination ∧ ¬ IsLocal4 e4 header.destination := by
      rw [← addressMtu]; exact broadcast
    have multicast' : cast = .Multicast ↔ V4MulticastArrival c e4 e6 st.groups4 st.groups6 link p header := by
      refine ⟨fun hc => ?_, fun ⟨ha, _, hg, hl, hs⟩ => multicast.mpr ⟨addressMtu.mpr ha, hg, hl, hs⟩⟩
      obtain ⟨ha, hg, hl, hs⟩ := multicast.mp hc
      have classDest : header.destination.val / 2 ^ 28 = 14 := by
        rcases hg with allHosts | joined
        · rw [allHosts]; decide
        · exact (cfg576.groups4_ok header.destination joined).1
      exact ⟨addressMtu.mp ha, classDest, hg, hl, hs⟩
    have noNot := nonNot.mpr (addressMtu.mpr addressed)
    have nonAcquiring : cast ≠ .Acquiring := by rw [castEq]; split_ifs <;> cases link <;> nofun
    have noFrag : (header.more_fragments || (header.fragment_offset != 0#u16)) = false := by
      have noneMore := more.trans whole.1
      have zero : header.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (offset.trans whole.2)
      simp [noneMore, zero]
    have quiet' : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
        byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧
        ¬ (byteAt (payload4 (wire p.val)) 0 = 8 ∧ byteAt (payload4 (wire p.val)) 1 = 0 ∧ cast = .Ours) := by
      intro checksum length
      obtain ⟨noRedirect, noEcho⟩ := quiet checksum length
      refine ⟨noRedirect, fun ⟨echo, code, localCast⟩ => noEcho ⟨echo, code, ?_, (ours'.mp localCast).2.2⟩⟩
      rw [← dst]; exact (ours'.mp localCast).2.1
    have callClock : callTime (callNow now) = callTime now := by
      simpa only [callNow_val, callTime] using congrArg (fun clock : U64 => clock.val) (callNow_callNow now)
    obtain ⟨a, host', out, action, delivery, received, clock, nextInv, outcome⟩ :=
      native_v4_deliver_icmp_without_echo_or_redirect atE.inv lowC (callNow now) t link p header cast taken
        wellFormed clean whole meaning head total ttl protocol src dst noNot nonAcquiring addressed
        ours' broadcast' multicast' (UScalar.eq_of_val_eq (protocol.trans icmp)) (by rw [callClock]; exact time) quiet'
    let s' := { sE with host := host' }
    have ran : (ipTakes R MB).arrive s now b = ok (a, s') := by
      dsimp only [ipTakes, b]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      dsimp only
      rw [entered, bind_ok, ← sEEq]
      unfold v4.arrive
      rw [taken, bind_ok]
      dsimp only
      rw [classRun, bind_ok]
      refine arrival_bind (match_cast_not cast noNot) ?_
      simp only [Bool.false_eq_true, ↓reduceIte, v4.is_fragment, noFrag, bind_ok, delivery]
      rfl
    obtain ⟨k4, k6, qa, stepAge, agedInv, agedEq⟩ :=
      nextInv.age_step t (by rw [atE.aged]; exact clockLe) (by rw [clock])
    let ev : IpEvolvedEv := .normal (.icmp4 t (wire p.val) (castOf link) out action [])
    let age : IpEvolvedEv := .normal (.age t k4 k6)
    have runsRecv : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
        (IpNativeEvolvedStep c₀) ((l ++ preN) ++ [ev]) { st with q := qE } :=
      atE.snoc_normal received (by simp [Whole.Ev.Reconfig])
    have cfgEq : ({ st with q := qE } : IpEvolvedState).hostConfig c₀ = cfg := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [atSt.addrs4Eq]
      exact hostsOfConfig_now atSt.cfgBase nextInv.six
    have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
        (IpNativeEvolvedStep c₀) ((l ++ preN) ++ [ev, age]) { st with q := qa } := by
      rw [show (l ++ preN) ++ [ev, age] = ((l ++ preN) ++ [ev]) ++ [age] by simp]
      exact .snoc runsRecv ⟨qa, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
        change Whole.Step (({ st with q := qE } : IpEvolvedState).hostConfig c₀) ipChoices qE _ qa
        rw [cfgEq]; exact stepAge), rfl⟩
    have runsInit : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ ((l ++ preN) ++ [ev, age]) { st with q := qa } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
    have kept : Kept r RfcFormIpReading.ipReading ((l ++ preN) ++ [ev, age]) (h ++ .below b :: answer a) := by
      refine kept_native_evolved_append runsInit atE.kept ?_ ?_ ?_ ?_
      · rcases outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;>
          simp [ipEvolvedBelow, ev, age, b, tookBelow, answer, RfcFormIpReading.ipReading, Whole.whole,
            Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev]
      · rcases outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;>
          simp [ipEvolvedAbove, ev, age, b, tookAbove, answer, Whole.whole, Machines.Rfc.ofSteps]
      · rcases outcome with ⟨rfl, rfl⟩ | ⟨u, rfl, readUp, pr, err, rfl⟩
        · exact .nil
        · cases out with
          | none | transport => exact False.elim readUp
          | error => exact .cons (readUp4_to_reading _ _ readUp) .nil
      · rcases outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;>
          simp [ipEvolvedDown, ev, age, b, downs, answer, Whole.whole, Machines.Rfc.ofSteps]
    have arrived : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s'
        ((l ++ preN) ++ [ev, age]) (h ++ .below b :: answer a) { st with q := qa } :=
      { atE with
        runs := runs, inv := agedInv, kept := kept
        v6_entries := by rw [agedEq]; exact atE.v6_entries
        aged := by rw [agedEq]; exact clock.symm
        now_eq := by
          rw [clock, show (l ++ preN) ++ [ev, age] = ((l ++ preN) ++ [ev]) ++ [age] by simp,
            IpLayerTop.latest_append, IpLayerTop.latest_append,
            latest_singleton_some _ _ t rfl, latest_singleton_some _ _ t rfl, ← atE.now_eq]
          omega }
    rw [List.append_assoc] at arrived runsInit
    have atTime0 : r.At t [ev, age] := by
      intro x mem tx timestamp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> (change some t = some tx at timestamp; exact (Option.some.inj timestamp).symm)
    have hands : Hands RfcFormIpReading.ipBack b a := by
      rcases outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;> trivial
    have atTime : r.At t (preN ++ [ev, age]) := Machines.Calls.at_append atN' atTime0
    refine ⟨a, s', ran, hands, Or.inl ⟨preN ++ [ev, age], fun _ => ⟨c, e4, e6, r4, r6, _, arrived⟩, atTime,
      ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        runsInit agedInv.heldNone (fun f hf => by rw [← mtu]; exact agedInv.owedWire f hf) atTime,
      ?_, ?_⟩⟩
    · intro held
      rcases outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;> cases held
    · intro u hu why back
      rcases outcome with ⟨rfl, _⟩ | ⟨up, eq, _, pr, err, isError⟩
      · cases hu
      · have sameUp : up = u := by rw [eq] at hu; exact layer.Arrival.Up.inj hu
        subst u
        exact ipNativeEvolvedRel_refused_v4_of_lt_576 (plain4 := plain4) now up arrived low
          (fun _ _ transport => by rw [isError] at transport; cases transport)
          ⟨_, isError⟩ why back

#print axioms ipNativeEvolvedAt_arrive_v4_icmp_without_echo_or_redirect_of_lt_576
#print axioms native_tick_and_set_now4
#print axioms native_v4_deliver_icmp_without_echo_or_redirect

end StackGlue.Poll
