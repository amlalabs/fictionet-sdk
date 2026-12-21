import StackProofs.Top.Glue.PollEntryIpConfiguredRedirectV4

/-! Configured IPv4 whole-datagram delivery (`v4.deliver`) and non-fragment
arrival (`v4.arrive`) specs directly on `IpConfiguredInv` with live static
routes (`r4`, `r6`), retained legacy IPv4 owed frames, and retained legacy
IPv4 reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerFrontFitting IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostA4 (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V4DeliverAndArriveNonFragConfigured

variable {R MB : Usize}

/-- Postcondition of `v4.deliver` directly on `IpConfiguredInv` with live `r4`
and arbitrary `now : U64`. Preserves all retained legacy IPv4 owed frames and
reassemblies; only ICMPv4 Echo Request / Redirect can hit the control-only
`LeftOwed` bailout after `Host.settle_owed`. -/
structure V4DeliverConfiguredPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h' : IpHostA4 R MB) : Prop where
  run : v4.deliver (StackEffect.Tx.ipMem R MB) s.host now h { cast := cast, link := link } p = ok (a, h')
  not_refused : match (generalizing := false) a with | .Refused _ => False | _ => True
  limit_last : h'.limit.last = s.host.limit.last
  now_ge : s.host.now.val ≤ h'.now.val
  outcome :
    -- Case 1: Non-ICMP transport datagram delivered upward with host unchanged.
    (h' = s.host ∧ v4Protocol (wire p.val) ≠ 1 ∧
      ∃ u out, a = .Up u ∧ Recv4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) out ∧
        ReadUp4 u (.upward out) ∧
        (∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4)) ∨
    -- Case 2: ICMPv4 control-only `LeftOwed` bailout after `Host.settle_owed`
    -- (all remaining owed frames fit and are preserved).
    (a = .Done ∧ v4Protocol (wire p.val) = 1 ∧
      LeftOwed (StackEffect.Tx.ipMem R MB) s.host now ∧
      ∃ st : SettleOwedConfiguredPost c e4 e6 r4 r6 g4 g6 s q now
          (max (min now.val (U64.max - 1)) s.host.now.val),
        h' = { s.host with icmp := st.ring, now := st.clock } ∧ 0 < h'.icmp.len.val) ∨
    -- Case 3: ICMPv4 processed (discarded, echo reply queued, redirect handled, or quoted error delivered).
    (v4Protocol (wire p.val) = 1 ∧
      h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      ∃ (q' : Whole.State),
        q'.reasm = q.reasm ∧ q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6 ∧
        IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q' ∧
        (a = .Done ∨
          ∃ u pr spec te, a = .Up u ∧
            QuotedUp c e4 e6 g4 g6 (wire p.val) ((payload4 (wire p.val)).drop 8) u pr spec te))

/-- Native `v4.deliver` directly on `IpConfiguredInv` with live `r4` and
arbitrary `now : U64`, with or without a default router. -/
theorem v4_deliver_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (hot : v4.taken_ingress p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hwh : Whole4 (wire p.val))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val))
    (htl : h.total_len.val = v4TotalLength (wire p.val))
    (htos : h.tos.val = v4Tos (wire p.val))
    (httl : h.ttl.val = v4Ttl (wire p.val))
    (hpr : h.protocol.val = v4Protocol (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val))
    (hdst : h.destination.val = v4Dst (wire p.val))
    (hcast_ne : cast ≠ .Not) (hcast_acq : cast ≠ .Acquiring)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (hbc : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    ∃ a h', V4DeliverConfiguredPost c e4 e6 r4 r6 g4 g6 s q now link p h cast a h' := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  have hhl_tl : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.fields.header_le_total
  have htl_le : v4TotalLength (wire p.val) ≤ p.length := by rw [← hlen]; exact hwf.fields.total_le_len
  by_cases hp1 : h.protocol = 1#u8
  · -- ICMPv4 path (`v4.icmp`).
    have hp1v : v4Protocol (wire p.val) = 1 := by rw [← hpr, hp1]; rfl
    obtain ⟨eff, host1, htick1, hnow1_eq, heff1_max, hlim1_eq, hinv1⟩ := tick_and_set_now4_configured hinv now
    have htick1' :
        (do
          let (now1, h1) ← Host.tick mem s.host now
          if h1.routes4_len != 0#usize then Host.set_now mem h1 now1 else ok h1) = ok host1 := htick1
    have hnow1_max : host1.now.val = max (min now.val (U64.max - 1)) s.host.now.val := by
      rw [hnow1_eq]; exact heff1_max
    have hnow1_ge : s.host.now.val ≤ host1.now.val := by rw [hnow1_max]; omega
    have hlim1 : host1.limit.last = s.host.limit.last := by rw [hlim1_eq]
    obtain ⟨msg, hmsg_op, hmsg_eq, _⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
          { start := h.header_len, «end» := h.total_len } ⦃ sl =>
          sl.val = p.val.slice h.header_len.val h.total_len.val ∧
          sl.length = h.total_len.val - h.header_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hmsg_w : wire msg.val = payload4 (wire p.val) := by
      rw [hmsg_eq, hhl, htl]; unfold payload4 slice v4HeaderLen; simp only [List.slice, wire_take, wire_drop]
    have hmsg_wlen : (payload4 (wire p.val)).length = msg.length := by rw [← hmsg_w, wire_length]
    obtain ⟨csum, hcsum_op, _⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
    have htick_assoc : ∀ {β : Type} (hx : IpHostA4 R MB) (f : IpHostA4 R MB → Result β),
        (do let (now1, h1) ← Host.tick mem hx now
            let h2 ← if h1.routes4_len != 0#usize then Host.set_now mem h1 now1 else ok h1
            f h2) =
        ((do let (now1, h1) ← Host.tick mem hx now
             if h1.routes4_len != 0#usize then Host.set_now mem h1 now1 else ok h1) >>= f) := by
      intro β hx f
      obtain ⟨eff0, h10, htp⟩ := host_tick_val mem hx now
      rw [htp.run, bind_ok, bind_ok]; rfl
    have htick_done :
        (do
          let (now1, h1) ← Host.tick mem s.host now
          if h1.routes4_len != 0#usize then do
            let h2 ← Host.set_now mem h1 now1
            ok (fictionet_core.layer.Arrival.Done, h2)
          else ok (fictionet_core.layer.Arrival.Done, h1)) =
        (ok (.Done, host1) :
          Result (fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken × IpHostA4 R MB)) := by
      have ht := htick1'
      obtain ⟨eff0, h10, htp⟩ := host_tick_val mem s.host now
      rw [htp.run, bind_ok] at ht ⊢
      change (if h10.routes4_len != 0#usize then Host.set_now mem h10 eff0 else ok h10) = ok host1 at ht
      change (if h10.routes4_len != 0#usize then do
          let h2 ← Host.set_now mem h10 eff0
          ok (fictionet_core.layer.Arrival.Done, h2)
        else ok (fictionet_core.layer.Arrival.Done, h10)) = _
      by_cases hr : (h10.routes4_len != 0#usize) = true
      · simp only [hr, ↓reduceIte] at ht ⊢; rw [ht, bind_ok]
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at ht ⊢
        rw [Result.ok_injective ht]
    have htick_bind : ∀ {β : Type} (f : IpHostA4 R MB → Result β),
        (do
          let (now1, h1) ← Host.tick mem s.host now
          let h2 ← if h1.routes4_len != 0#usize then Host.set_now mem h1 now1 else ok h1
          f h2) = f host1 := by
      intro β f; rw [htick_assoc s.host f, htick1', bind_tc_ok]
    let ArrT := fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken
    let echoK : IpHostA4 R MB → Result (ArrT × IpHostA4 R MB) := fun hx => do
      let (now1, h2) ← Host.tick mem hx now
      let h3 ← if h2.routes4_len != 0#usize then Host.set_now mem h2 now1 else ok h2
      let i2 ← Slice.index_usize msg 4#usize
      let i3 ← Slice.index_usize msg 5#usize
      let i4 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3]))
      let i5 ← Slice.index_usize msg 6#usize
      let i6 ← Slice.index_usize msg 7#usize
      let i7 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6]))
      let h4 ← v4.echo mem h3 h { identifier := i4, sequence := i7 } p
      ok (fictionet_core.layer.Arrival.Done, h4)
    let redirK : IpHostA4 R MB → Result (ArrT × IpHostA4 R MB) := fun hx => do
      let (now1, h2) ← Host.tick mem hx now
      let h3 ← if h2.routes4_len != 0#usize then Host.set_now mem h2 now1 else ok h2
      let h4 ← v4.handle_redirect mem h3 h.source msg
      ok (fictionet_core.layer.Arrival.Done, h4)
    have hpref : v4.deliver mem s.host now h { cast := cast, link := link } p =
        (if (Slice.len msg < 8#usize) || (csum != 0#u16) then ok (fictionet_core.layer.Arrival.Done, host1)
         else do
           let kind ← Slice.index_usize msg 0#usize
           let code ← Slice.index_usize msg 1#usize
           if kind = 8#u8 then do
             let b ← match cast with
               | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false
               | .Not => ok false | .Acquiring => ok false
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
           else if ((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8) then ok (fictionet_core.layer.Arrival.Done, host1)
           else do
             let o1 ← v4.quoted mem host1 h { cast := cast, link := link } p
             match o1 with | none => ok (fictionet_core.layer.Arrival.Done, host1) | some e => ok (fictionet_core.layer.Arrival.Up e, host1)) := by
      unfold v4.deliver v4.icmp
      simp only [hicmp_n, hp1, ↓reduceIte, hot, bind_ok, hmsg_op, hcsum_op]
      by_cases hbad0 : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
      · simp only [hbad0, ↓reduceIte]; exact htick_done
      · simp only [hbad0, Bool.false_eq_true, ↓reduceIte]
        have bc : ∀ {α β : Type} (x : Result α) (f g : α → Result β), (∀ a, f a = g a) → (do let y ← x; f y) = (do let y ← x; g y) :=
          fun _ _ _ h => by rw [funext h]; rfl
        refine bc _ _ _ fun kind => bc _ _ _ fun code => ?_
        by_cases hk8 : kind = 8#u8
        · simp only [hk8, ↓reduceIte]
          refine bc _ _ _ fun b => ?_
          by_cases hcb : ((code = 0#u8) && b) = true
          · simp only [hcb, ↓reduceIte]; rfl
          · simp only [hcb, Bool.false_eq_true, ↓reduceIte]; exact htick_done
        · simp only [hk8, ↓reduceIte]
          by_cases hk5 : kind = 5#u8
          · simp only [hk5, ↓reduceIte]; rfl
          · simp only [hk5, ↓reduceIte]; exact htick_bind _
    have hdone1 : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) →
        ∃ a h', V4DeliverConfiguredPost c e4 e6 r4 r6 g4 g6 s q now link p h cast a h' :=
      fun hrun => ⟨.Done, host1, hrun, trivial, hlim1, hnow1_ge,
        Or.inr (Or.inr ⟨hp1v, hnow1_max, q, rfl, rfl, rfl, hinv1, Or.inl rfl⟩)⟩
    by_cases hbad : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
    · exact hdone1 (by rw [hpref, hbad]; rfl)
    have hbad_f : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = false := Bool.eq_false_iff.mpr hbad
    have h8m : 8 ≤ msg.length := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad_f
      have : ¬ msg.length < 8 := hbad_f.1; omega
    obtain ⟨kind, hkind, _⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
    obtain ⟨code, hcode, _⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
    -- Helper to execute `echoK` or `redirK` on any settled host `hx` satisfying `IpConfiguredInv`;
    -- `full` is the branch's test of the reply ring (Echo: no room; Redirect: anything owed).
    have run_settle_branch :
        ∀ (full : IpHostA4 R MB → Prop) [DecidablePred full]
          (hfull_pos : ∀ (hx : IpHostA4 R MB) (qx : Whole.State),
            IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := hx } qx → full hx → 0 < hx.icmp.len.val)
          (kfn : IpHostA4 R MB → Result (ArrT × IpHostA4 R MB))
          (hk_ok : ∀ (hx : IpHostA4 R MB) (qx : Whole.State),
            IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := hx } qx →
            hx.limit.last = s.host.limit.last → s.host.now.val ≤ hx.now.val →
            hx.now.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
            qx.reasm = q.reasm → qx.sent4 = q.sent4 → qx.errors6 = q.errors6 →
            ∃ h4 q4, kfn hx = ok (.Done, h4) ∧ h4.limit.last = s.host.limit.last ∧
              h4.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
              q4.reasm = q.reasm ∧ q4.sent4 = q.sent4 ∧ q4.errors6 = q.errors6 ∧
              IpConfiguredInv c e4 e6 r4 r6 g4 g6 { s with host := h4 } q4),
        v4.deliver mem s.host now h { cast := cast, link := link } p =
          (if full s.host then do
             let hs ← Host.settle_owed mem s.host now
             if full hs then ok (.Done, hs) else kfn hs
           else kfn s.host) →
        ∃ a h', V4DeliverConfiguredPost c e4 e6 r4 r6 g4 g6 s q now link p h cast a h' := by
      intro full _ hfull_pos kfn hk_ok hstep_eq
      by_cases hlen0 : full s.host
      · obtain ⟨st⟩ := settle_owed_configured hinv now (max (min now.val (U64.max - 1)) s.host.now.val)
        let hs : IpHostA4 R MB := { s.host with icmp := st.ring, now := st.clock }
        have hst_run : Host.settle_owed mem s.host now = ok hs := st.run
        have hhs_now_ge : s.host.now.val ≤ hs.now.val := by
          show s.host.now.val ≤ st.clock.val
          by_cases hd : st.drops = []
          · rw [(st.none_dropped hd).1]
          · rw [st.now_eq hd]; exact Nat.le_max_right _ _
        have hhs_now_le : hs.now.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := by
          show st.clock.val ≤ _
          by_cases hd : st.drops = []
          · rw [(st.none_dropped hd).1]; exact Nat.le_max_right _ _
          · rw [st.now_eq hd]
        by_cases hslen : full hs
        · have hspos : 0 < hs.icmp.len.val := hfull_pos hs st.state st.inv hslen
          have hlo : LeftOwed mem s.host now := by
            obtain ⟨entries, active, o, h1, h2, h3⟩ := st.ring_eq
            exact ⟨entries, active, o, st.ring, h1, h2, h3, by scalar_tac⟩
          exact ⟨.Done, hs, by rw [hstep_eq]; simp only [hlen0, ↓reduceIte, hst_run, bind_ok, hslen], trivial,
            rfl, hhs_now_ge, Or.inr (Or.inl ⟨rfl, hp1v, hlo, st, rfl, by scalar_tac⟩)⟩
        · obtain ⟨h4, q4, hk4, hlim4, hnow4, hr4q, hs4q, he6q, hinv4⟩ := hk_ok hs st.state
            st.inv rfl hhs_now_ge hhs_now_le (by rw [st.stateEq]) (by rw [st.stateEq]) (by rw [st.stateEq])
          exact ⟨.Done, h4, by rw [hstep_eq]; simp only [hlen0, ↓reduceIte, hst_run, bind_ok, hslen, hk4], trivial, hlim4,
            by rw [hnow4]; omega, Or.inr (Or.inr ⟨hp1v, hnow4, q4, hr4q, hs4q, he6q, hinv4, Or.inl rfl⟩)⟩
      · obtain ⟨h4, q4, hk4, hlim4, hnow4, hr4q, hs4q, he6q, hinv4⟩ := hk_ok s.host q
          hinv rfl (Nat.le_refl _) (by omega) rfl rfl rfl
        exact ⟨.Done, h4, by rw [hstep_eq]; simp only [hlen0, ↓reduceIte, hk4], trivial, hlim4,
          by rw [hnow4]; omega, Or.inr (Or.inr ⟨hp1v, hnow4, q4, hr4q, hs4q, he6q, hinv4, Or.inl rfl⟩)⟩
    by_cases hk8 : kind = 8#u8
    · cases hcb : ((code = 0#u8) && (match cast with | .Ours => true | _ => false)) with
      | false =>
        refine hdone1 ?_
        rw [hpref, hbad_f]; simp only [Bool.false_eq_true, ↓reduceIte, hkind, hcode, hk8, bind_ok]
        cases cast <;> (simp only [bind_ok]; rw [hcb]; rfl)
      | true =>
        refine run_settle_branch (fun hx => hx.icmp.len >= hx.icmp.count) (fun hx qx hix hf => by
            have : 0 < hx.icmp.count.val := hix.owed.count_pos; have : hx.icmp.count.val ≤ hx.icmp.len.val := hf; omega) echoK ?_ ?_
        · intro hx qx hinvx hlimx hge_x hle_x hrx hsx hex
          obtain ⟨effx, h3, ht3, hnow3_eq, heffx_max, hlim3_eq, hinv3⟩ := tick_and_set_now4_configured hinvx now
          change effx.val = max (min now.val (U64.max - 1)) hx.now.val at heffx_max
          change h3.limit = hx.limit at hlim3_eq
          have ht3' :
              (do
                let (now1, h1) ← Host.tick mem hx now
                if h1.routes4_len != 0#usize then Host.set_now mem h1 now1 else ok h1) = ok h3 := ht3
          obtain ⟨i2, hi2, _⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
          obtain ⟨i3, hi3, _⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
          obtain ⟨i5, hi5, _⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
          obtain ⟨i6, hi6, _⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
          let idU := core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3])
          let sqU := core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6])
          have hhl60 : h.header_len.val ≤ 60 := by
            rw [hhl]; unfold v4HeaderLen; have : v4Ihl (wire p.val) < 16 := by unfold v4Ihl; omega
            omega
          have hhl8 : h.header_len.val + 8 ≤ h.total_len.val := by
            have : msg.length = h.total_len.val - h.header_len.val := by
              rw [← hmsg_wlen]; unfold payload4 slice; rw [List.length_take, List.length_drop, hlen]
              have : v4HeaderLen (wire p.val) = v4Ihl (wire p.val) * 4 := rfl
              omega
            omega
          obtain ⟨h4, owe, hecho⟩ := v4_echo_configured hinv3 h { identifier := idU, sequence := sqU } p
            hhl60 hhl8 (by omega)
          have hrun_echo : v4.echo mem h3 h { identifier := idU, sequence := sqU } p = ok h4 := hecho.run
          have hk_run : echoK hx = ok (.Done, h4) := by
            have hl1 : lift (core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3])) = ok idU := rfl
            have hl2 : lift (core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6])) = ok sqU := rfl
            dsimp only [echoK]
            rw [htick_assoc hx _, ht3', bind_tc_ok, hi2, bind_ok, hi3, bind_ok, hl1, bind_ok, hi5, bind_ok, hi6, bind_ok, hl2, bind_ok]
            change (do let h4' ← v4.echo mem h3 h { identifier := idU, sequence := sqU } p; ok (fictionet_core.layer.Arrival.Done, h4')) = _
            rw [hrun_echo, bind_tc_ok]
          refine ⟨h4, { qx with owed := qx.owed ++ owe }, hk_run,
            by rw [hecho.same_non_icmp, hlim3_eq]; exact hlimx,
            by rw [hecho.same_non_icmp, hnow3_eq, heffx_max]; omega,
            hrx, hsx, hex, hecho.inv⟩
        · rw [hpref, hbad_f]; simp only [Bool.false_eq_true, ↓reduceIte, hkind, hcode, hk8, bind_ok]
          cases cast <;> (simp only [bind_ok]; rw [hcb]; rfl)
    · by_cases hk5 : kind = 5#u8
      · refine run_settle_branch (fun hx => hx.icmp.len > 0#usize) (fun hx _ _ hf => by
            have : (0#usize).val < hx.icmp.len.val := hf; simpa using this) redirK ?_ ?_
        · intro hx qx hinvx hlimx hge_x hle_x hrx hsx hex
          obtain ⟨effx, h3, ht3, hnow3_eq, heffx_max, hlim3_eq, hinv3⟩ := tick_and_set_now4_configured hinvx now
          change effx.val = max (min now.val (U64.max - 1)) hx.now.val at heffx_max
          change h3.limit = hx.limit at hlim3_eq
          have ht3' :
              (do
                let (now1, h1) ← Host.tick mem hx now
                if h1.routes4_len != 0#usize then Host.set_now mem h1 now1 else ok h1) = ok h3 := ht3
          obtain ⟨h4, owed4, hred⟩ := v4_handle_redirect_configured hinv3 h.source msg
          have hrun_red : v4.handle_redirect mem h3 h.source msg = ok h4 := hred.run
          have hk_run : redirK hx = ok (.Done, h4) := by
            dsimp only [redirK]
            rw [htick_assoc hx _, ht3', bind_tc_ok, hrun_red, bind_ok]
          have hnow4 : h4.now.val = max (min now.val (U64.max - 1)) s.host.now.val := by
            rw [hred.now_kept, hnow3_eq, heffx_max]; omega
          have hlim4 : h4.limit.last = s.host.limit.last := by
            rw [hred.limit_last, hlim3_eq]; exact hlimx
          rcases hred.outcome with ⟨_, _, hinv4⟩ | ⟨qsrc, qdst, qtos, gw, _, _, _, _, _, _, hinv4⟩
          · exact ⟨h4, qx, hk_run, hlim4, hnow4, hrx, hsx, hex, hinv4⟩
          · exact ⟨h4, { qx with
              paths := { qx.paths with routes := [⟨⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩, natBytes 4 gw.val⟩] }
              owed := owed4 }, hk_run, hlim4, hnow4, hrx, hsx, hex, hinv4⟩
        · rw [hpref, hbad_f]; simp only [Bool.false_eq_true, ↓reduceIte, hkind, hcode, bind_ok]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hk8), ite_eq_left_of_eq_true _ _ (eq_true hk5)]
      · by_cases hoth : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = true
        · exact hdone1 (by rw [hpref, hbad_f]; simp only [Bool.false_eq_true, ↓reduceIte, hkind, hcode, hk8, hk5, hoth, bind_ok])
        · have hoth_f : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = false := Bool.eq_false_iff.mpr hoth
          obtain ⟨s4_1, hs4_1, hs4le_1, hs4eq_1⟩ := hinv1.addr4
          obtain ⟨oq, hoq, hq_post⟩ := ok_of_spec
            (quoted_spec mem c e4 e6 g4 g6 hinv.cfgOk host1 s4_1 hs4_1 hs4le_1 hs4eq_1
              h { cast := cast, link := link } p (wire p.val) rfl hwf hhl htl httl hsrc hdst
              (by rw [hmsg_wlen]; exact h8m) hcast_ne haddr hours hbc)
          cases oq with
          | none =>
            exact hdone1 (by rw [hpref, hbad_f]; simp only [Bool.false_eq_true, ↓reduceIte, hkind, hcode, hk8, hk5, hoth_f, bind_ok, hoq])
          | some e =>
            obtain ⟨pr, spec, te, hqu⟩ := hq_post
            exact ⟨.Up e, host1,
              by rw [hpref, hbad_f]; simp only [Bool.false_eq_true, ↓reduceIte, hkind, hcode, hk8, hk5, hoth_f, bind_ok, hoq],
              trivial, hlim1, hnow1_ge,
              Or.inr (Or.inr ⟨hp1v, hnow1_max, q, rfl, rfl, rfl, hinv1, Or.inr ⟨e, pr, spec, te, rfl, hqu⟩⟩)⟩
  · -- Non-ICMP transport datagram.
    have hp1v : v4Protocol (wire p.val) ≠ 1 := fun hc => hp1 (UScalar.eq_of_val_eq (hpr.trans hc))
    obtain ⟨pkt, hpkt_op, hpkt_val, hpkt_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := h.total_len } ⦃ sl =>
          sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hpkt_w : wire pkt.val = datagram4 (wire p.val) := by
      rw [hpkt_val, htl]; unfold datagram4; simp [List.slice, wire_take]
    have hclean : Clean4 (wire p.val) := by
      have taken := taken_ingress_spec p; rw [hot, WP.spec_ok] at taken; exact taken.1.clean
    have hacc : Accepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := ⟨hwf, hwh, haddr, hclean⟩
    obtain ⟨dg, hdg⟩ := datagram_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
      h cast link pkt (wire p.val) hwf hwh hp1v hpkt_w hhl htl hsrc hdst htos hcast_ne hcast_acq haddr hours hbc
    obtain ⟨spec_d, ifaces, hrecv⟩ := hdg.received
    have hrun : v4.deliver mem s.host now h { cast := cast, link := link } p =
        ok (.Up (.Upward (.Transport h.protocol dg)), s.host) := by
      unfold v4.deliver; simp only [hicmp_n, hp1, ↓reduceIte, hpkt_op, bind_ok, hdg.run]
    exact ⟨.Up (.Upward (.Transport h.protocol dg)), s.host, hrun, trivial, rfl, Nat.le_refl _,
      Or.inl ⟨rfl, hp1v, _, .transport (v4Protocol (wire p.val))
          (received4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) spec_d ifaces), rfl,
        Recv4TransportFields.spec {
          accepted := hacc, protocol_eq := rfl, protocol_ne_icmp := hp1v,
          upper := by simp [hostOf, RfcFormIpReading.ipHostOf, hp1v], dest_spec := spec_d,
          interfaces := ifaces, spec_dest := hrecv.spec_dest,
          interface_addresses := hrecv.interface_addresses, received := rfl },
        ⟨hpr, hrecv.read⟩, fun pr d hu => by
        injection hu with hu; injection hu with _ hu; subst hu
        have htl20 : 20 ≤ v4TotalLength (wire p.val) := by
          have := hwf.fields.ihl_ge_5; have := hwf.fields.header_le_total; omega
        have hlen_dg : dg.packet.length = v4TotalLength (wire p.val) := by
          rw [hdg.packet_eq, hpkt_len, htl]
        have hv4_dg : byteAt (wire dg.packet.val) 0 / 16 = 4 := by
          rw [hdg.packet_eq, hpkt_w]; unfold datagram4 byteAt; rw [List.getElem?_take_of_lt (by omega)]
          exact hwf.fields.version_4
        exact ⟨by omega, hv4_dg⟩⟩⟩

/-- Native `v4.arrive` for any non-fragment IPv4 packet (malformed, unaddressed,
acquiring, or whole datagram) directly on `IpConfiguredInv` with live `r4` and
arbitrary `now : U64`. -/
theorem v4_arrive_nonfrag_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (hwhole : ∀ h, v4.taken_ingress p = ok (some h) →
      (h.more_fragments || (h.fragment_offset != 0#u16)) = false) :
    ∃ a s',
      v4.arrive (StackEffect.Tx.ipMem R MB) s now link p = ok (a, s') ∧
      (match (generalizing := false) a with | .Refused _ => False | _ => True) ∧
      s'.reasm = s.reasm ∧ s'.host.limit.last = s.host.limit.last ∧ s.host.now.val ≤ s'.host.now.val ∧
      ((s' = s ∧ (a = .Done ∨ ∃ u out, a = .Up u ∧
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv4 (wire p.val) (castOf link) out) q ∧
          ReadUp4 u (.upward out))) ∨
       (∃ h cast, V4DeliverConfiguredPost c e4 e6 r4 r6 g4 g6 s q now link p h cast a s'.host ∧
         s' = { s with host := s'.host })) := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_ingress_spec p)
  cases ot with
  | none =>
    exact ⟨.Done, s, by unfold v4.arrive; rw [hot, bind_ok], trivial, rfl, rfl, Nat.le_refl _,
      Or.inl ⟨rfl, Or.inl rfl⟩⟩
  | some h =>
    obtain ⟨hwf, _, _, _, hhl, htl, htos, _, _, hmf, hfo, httl, hpr, hsrc, hdst⟩ := htaken.left
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
        hinv.groups4Len hinv.groups4Take (by rw [hinv.cfgEq]; exact hinv.anyIpOff) (by rw [hinv.cfgEq])
        h.source h.destination link)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hwf.1 h.source h.destination hsrc hdst link
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, hbc, _⟩ := haddr_iff
    by_cases hac_not : ac = .Not
    · have hna : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := fun ha => hne_not.mpr ha hac_not
      obtain ⟨a, out, hun⟩ := unaddressed4_arrive_spec mem s h q c e4 e6 g4 g6
        s4 hs4 hs4le hs4eq (by rw [hinv.cfgEq]) hinv.acquiring4 now link p hot (hac_not ▸ hac) hna
      refine ⟨a, s, hun.run, ?_, rfl, rfl, Nat.le_refl _, Or.inl ⟨rfl, ?_⟩⟩
      · rcases hun.outcome with ⟨rfl, _⟩ | ⟨up, rfl, _, _⟩ <;> trivial
      · rcases hun.outcome with ⟨rfl, _⟩ | ⟨up, rfl, hread, _⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨up, out, rfl, hun.step, hread⟩
    · have haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := hne_not.mp hac_not
      have hac_acq : ac ≠ .Acquiring := by rw [hac_eq]; split_ifs <;> cases link <;> nofun
      have hfrag_f := hwhole h hot
      have hwh : Whole4 (wire p.val) := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hfrag_f
        exact ⟨by rw [← hmf, hfrag_f.1], by rw [← hfo, hfrag_f.2]; rfl⟩
      obtain ⟨a, h', hdeliv⟩ := v4_deliver_configured hinv now link p h ac hot
        hwf hwh hhl htl htos httl hpr hsrc hdst hac_not hac_acq haddr hours hbc
      have harr : v4.arrive mem s now link p = ok (a, { s with host := h' }) := by
        have hdeliv_run : v4.deliver mem s.host now h { cast := ac, link := link } p = ok (a, h') := hdeliv.run
        unfold v4.arrive; rw [hot, bind_ok]; dsimp only
        rw [hac, bind_ok]
        cases ac with
        | Not => exact absurd rfl hac_not
        | Ours | Broadcast | Multicast | Acquiring =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, v4.is_fragment, hfrag_f, hdeliv_run]; rfl
      exact ⟨a, { s with host := h' }, harr, hdeliv.not_refused, rfl, hdeliv.limit_last, hdeliv.now_ge,
        Or.inr ⟨h, ac, hdeliv, rfl⟩⟩

end V4DeliverAndArriveNonFragConfigured

#print axioms v4_deliver_configured
#print axioms v4_arrive_nonfrag_configured

end StackGlue.Poll
