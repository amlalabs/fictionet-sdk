import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Redirect
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedOwed
import IpLayer.Lemmas.V4.Deliver.Answer4OfErrorKind
import IpLayer.Lemmas.V4.Deliver.V4DeliverAnswers

/-! Evolved IPv4 whole-datagram delivery (`v4_deliver_evolved`) directly on
`IpEvolvedInv` with live static routes `r4`/`r6`, handling transport datagrams,
ICMPv4 Echo Request (with `settle_owed` + `v4_echo_evolved`), ICMPv4 Redirect
(with `settle_owed` + `v4_handle_redirect_evolved`), ICMPv4 quoted errors
(`v4.quoted`), and all quiet/malformed ICMPv4 paths. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV4Del (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section EvolvedV4Deliver

variable {R MB : Usize}

private theorem set_now_preserves_icmp_redir {h h' : IpHostV4Del R MB} {now : U64}
    (hs : Host.set_now (StackEffect.Tx.ipMem R MB) h now = ok h') :
    h'.icmp = h.icmp ∧ redirOf h' = redirOf h ∧ h'.redirect4_set = h.redirect4_set := by
  unfold Host.set_now at hs; rw [call_time_eq, bind_ok] at hs
  split_ifs at hs <;> (simp only [bind_ok] at hs; have := Result.ok_injective hs; subst this; exact ⟨rfl, rfl, rfl⟩)

private theorem tick_and_set_now4_keep
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ eff h',
      (do
        let (now1, h1) ← Host.tick (StackEffect.Tx.ipMem R MB) s.host now
        if h1.routes4_len != 0#usize then Host.set_now (StackEffect.Tx.ipMem R MB) h1 now1
        else ok h1) = ok h' ∧
      h'.now = eff ∧ eff.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
      eff.val < U64.max ∧ s.host.now.val ≤ eff.val ∧
      h'.limit = s.host.limit ∧ h'.config = s.host.config ∧
      h'.icmp = s.host.icmp ∧ redirOf h' = redirOf s.host ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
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
    obtain ⟨hicmp2, hred2, _⟩ := set_now_preserves_icmp_redir hset
    refine ⟨eff, h2, ?_, hnow2.trans hct_eff, heff_val, heff_lt, heff_ge, hlim2,
      by rw [hinv2.cfgEq, hinv.cfgEq], hicmp2, hred2, hinv2⟩
    rw [htick.run, bind_ok]; change (if s.host.routes4_len != 0#usize then _ else _) = _
    have hne : (s.host.routes4_len != 0#usize) = true := by simpa using hr4
    simp only [hne, ↓reduceIte]; exact hset

/-- Single evolved RFC step produced by `v4.deliver` after any `settle_owed` drops. -/
structure V4DeliverStepEvolved
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q q0 : Whole.State) (drops : List StackBoundary.Frame) (now : U64) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h' : IpHostV4Del R MB) (sg4 : Option U32) (ev : Whole.Ev) (q1 : Whole.State) : Prop where
  not_reconfig : ¬ ev.Reconfig
  route_ok : ∀ gw, sg4 = some gw →
    ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 (max (min now.val (U64.max - 1)) s.host.now.val) (some gw.bv)
  step : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices q0 ev q1
  below : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv4 (wire p.val) (castOf link))]
  above : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = []
  up : match a with
    | .Done => (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
    | .Up u => ∃ u', (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [u'] ∧ ReadUp4 u u' ∧
        ∀ pr d, u = .Upward (.Transport pr d) → 20 ≤ d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4
    | .Held | .Refused _ => False
  down : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = []
  time : ((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∧ h'.now = s.host.now ∧ sg4 = none ∧ drops = [] ∧ q1.aged = q.aged) ∨
    ((Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t ∧ h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val)
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q1
  no_stale : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) → r4 = [] ∨ NoStaleRoute4 (redirOf h') q1.paths
  limit_last : h'.limit.last = s.host.limit.last
  sent4 : q1.sent4 = q.sent4
  errors6 : q1.errors6 = q.errors6
  reasm_eq : q1.reasm = q.reasm

/-- Control-only bailout of `v4.deliver` when an owed ICMP message still fits
after `Host.settle_owed`. -/
structure V4DeliverLeftOwedEvolved
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q q0 : Whole.State) (now : U64)
    (p : Slice U8) (drops : List StackBoundary.Frame)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h' : IpHostV4Del R MB) : Prop where
  arrival_done : a = .Done
  limit_last : h'.limit.last = s.host.limit.last
  icmp_protocol : v4Protocol (wire p.val) = 1
  left_owed : IpLayerFrontFitting.LeftOwed (StackEffect.Tx.ipMem R MB) s.host now
  owed_left : q0.owed ≠ []
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q0
  no_stale : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) → r4 = [] ∨ NoStaleRoute4 (redirOf h') q0.paths
  none_dropped : drops = [] → h' = s.host
  now_ticked : drops ≠ [] → h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val

/-- Postcondition of `v4.deliver` directly on `IpEvolvedInv`. -/
structure V4DeliverEvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h' : IpHostV4Del R MB) : Prop where
  run : v4.deliver (StackEffect.Tx.ipMem R MB) s.host now h { cast := cast, link := link } p = ok (a, h')
  outcome : ∃ drops q0,
    Machines.Rfc.Runs (fun x => x = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (drops.map (.outTooBig t)) q0 ∧
    q0 = { q with owed := q0.owed } ∧
    ((∃ sg4 ev q1, V4DeliverStepEvolved c e4 e6 r4 r6 g4 g6 s q q0 drops now t link p a h' sg4 ev q1) ∨
     V4DeliverLeftOwedEvolved c e4 e6 r4 r6 g4 g6 s q q0 now p drops a h')

/-- Native `v4.deliver` directly on `IpEvolvedInv` with arbitrary live static
routes `r4`/`r6`. Completely unconditional when `r4 = []`. -/
theorem v4_deliver_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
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
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ a h', V4DeliverEvolvedPost c e4 e6 r4 r6 g4 g6 s q now t link p h cast a h' := by
  let mem := StackEffect.Tx.ipMem R MB
  have allowed := taken_source_route_allowed hot
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hacc : Accepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := ⟨hwf, hwh, haddr, hclean⟩
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  by_cases hp1 : h.protocol = 1#u8
  · have hp1v : v4Protocol (wire p.val) = 1 := by rw [← hpr, hp1]; rfl
    obtain ⟨eff, host1, htick_set, hnow1_eq, heff_val, _, _, hlim1_eq, _, _, hred1_eq, hinv1⟩ :=
      tick_and_set_now4_keep hinv now
    have hnow1_max : host1.now.val = max (min now.val (U64.max - 1)) s.host.now.val := by
      rw [hnow1_eq]; exact heff_val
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
    have htick_assoc : ∀ {β : Type} (hx : IpHostV4Del R MB) (f : IpHostV4Del R MB → Result β),
        (do let (now1, host1') ← Host.tick mem hx now
            let host2 ← if host1'.routes4_len != 0#usize then Host.set_now mem host1' now1 else ok host1'
            f host2) =
        ((do let (now1, host1') ← Host.tick mem hx now
             if host1'.routes4_len != 0#usize then Host.set_now mem host1' now1 else ok host1') >>= f) := by
      intro β hx f; obtain ⟨_, _, htp⟩ := host_tick_val mem hx now; rw [htp.run, bind_ok, bind_ok]; rfl
    have htick_bind : ∀ {β : Type} (f : IpHostV4Del R MB → Result β),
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
          fictionet_interface_packets.Taken × IpHostV4Del R MB)) := by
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
    let echoK : IpHostV4Del R MB → Result (fictionet_core.layer.Arrival
        (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_packets.Taken × IpHostV4Del R MB) := fun hx => do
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
    let redirK : IpHostV4Del R MB → Result (fictionet_core.layer.Arrival
        (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_packets.Taken × IpHostV4Del R MB) := fun hx => do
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
    have hno_stale1 : (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) → r4 = [] ∨ NoStaleRoute4 (redirOf host1) q.paths :=
      fun h => by rw [hred1_eq]; exact h
    by_cases hbad : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
    · have hnia : ¬ IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := by
        intro hia; obtain ⟨hcv, h8, _⟩ := hia.2.2 none; unfold control4 at hcv h8; rw [hmsg_wlen] at h8
        have hlt8_f : ¬ (Slice.len msg < 8#usize) := by change ¬ (msg.length < 8); omega
        have hcs0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
        simp [hlt8_f, hcs0] at hbad
      refine ⟨.Done, host1, ⟨by rw [hdeliv_prefix, hbad]; simp only [↓reduceIte],
        ⟨[], q, .nil rfl, rfl, Or.inl ⟨none, .icmp4 t (wire p.val) (castOf link) .none .discard [], q, {
          not_reconfig := by simp [Whole.Ev.Reconfig]
          route_ok := fun _ h => by cases h
          step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
            icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := fun h => hnia h.left
            answer := ⟨fun h => absurd h hnia, fun _ => ⟨rfl, rfl, rfl⟩⟩, rerouted := rerouted_refl _ _ _
            state_eq := by cases q; simp [RfcFormIpReading.ipHostChoices] }
          below := rfl, above := rfl, up := rfl, down := rfl, time := Or.inr ⟨rfl, hnow1_max⟩
          inv := hinv1, no_stale := hno_stale1, limit_last := by rw [hlim1_eq], sent4 := rfl, errors6 := rfl, reasm_eq := rfl }⟩⟩⟩⟩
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
        by_cases hcond8 : (code = 0#u8) ∧ cast = .Ours
        · obtain ⟨hc0_u, hcast_ours⟩ := hcond8
          have hc0 : byteAt (payload4 (wire p.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
          obtain ⟨_, hloc_d, _⟩ := hours.mp hcast_ours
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
          have hecho_from : ∀ (hx : IpHostV4Del R MB) (qx : Whole.State),
              IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hx } qx →
              hx.icmp.len.val < hx.icmp.count.val → hx.icmp.count = s.host.icmp.count →
              hx.limit.last = s.host.limit.last → redirOf hx = redirOf s.host → qx = { q with owed := qx.owed } →
              s.host.now.val ≤ hx.now.val → hx.now.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
              ∃ h' sg4 ev q1, echoK hx = ok (.Done, h') ∧
                ∀ drops, V4DeliverStepEvolved c e4 e6 r4 r6 g4 g6 s q qx drops now t link p .Done h' sg4 ev q1 := by
            intro hx qx hinvx hlenx hcntx hlimx hredx hqx hge hle
            obtain ⟨effx, hx1, hts, hnowx1, heffx, _, _, hlimx1, _, hicmpx1, hredx1, hinvx1⟩ :=
              tick_and_set_now4_keep hinvx now
            have heffx' : effx.val = max (min now.val (U64.max - 1)) s.host.now.val := by
              change effx.val = max (min now.val (U64.max - 1)) hx.now.val at heffx; omega
            have hnsx1 : r4 = [] ∨ NoStaleRoute4 (redirOf hx1) qx.paths := by
              rw [hredx1, hredx, hqx]; exact hns
            obtain ⟨h', hecho_post⟩ := v4_echo_evolved (plain4 := plain4) hinvx1 hnsx1 h { identifier := idU, sequence := sqU } p
              (wire p.val) rfl hwf hwh hclean allowed hp1v (castOf link) haddr hloc_d
              hhl htl hsrc hdst d_m hdm hdm_pay h8 hcv ht8 hc0 hmean_echo t
            rcases hecho_post.outcome with ⟨hpos, _⟩ | ⟨act, owe, sg4, hrok, hans, hinv'⟩
            · exfalso
              change hx1.icmp.len.val = hx1.icmp.count.val at hpos
              rw [hicmpx1] at hpos; dsimp only at hpos; omega
            · have hred_h' : redirOf h' = redirOf s.host := by
                have hsni := hecho_post.same_non_icmp
                calc redirOf h' = redirOf hx1 := by rw [hsni]; rfl
                  _ = redirOf s.host := hredx1.trans hredx
              have hec : v4.echo mem hx1 h { identifier := idU, sequence := sqU } p = ok h' := hecho_post.run
              refine ⟨h', sg4, .icmp4 t (wire p.val) (castOf link) .none act owe, { qx with owed := qx.owed ++ owe },
                by dsimp only [echoK]; rw [htick_assoc hx _, hts, bind_tc_ok]; simp only [hi2, hi3, hi5, hi6, lift, bind_ok]
                   change (do let h4 ← v4.echo mem hx1 h { identifier := idU, sequence := sqU } p; ok (fictionet_core.layer.Arrival.Done, h4)) = _
                   rw [hec, bind_tc_ok],
                fun _ =>
                { not_reconfig := by simp [Whole.Ev.Reconfig]
                  route_ok := fun gw hgw => by rw [← heffx', ← hnowx1]; exact hrok gw hgw
                  step := StepIcmp4Facts.step (paths := qx.paths) (owed' := qx.owed) {
                    icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none
                    answer := hans, rerouted := rerouted_refl _ _ _
                    state_eq := by simp [RfcFormIpReading.ipHostChoices] }
                  below := rfl, above := rfl, up := rfl, down := rfl
                  time := Or.inr ⟨rfl, by rw [hecho_post.now_kept, hnowx1, heffx']⟩
                  inv := hinv', no_stale := fun h => by rw [hred_h', hqx]; exact h
                  limit_last := by rw [hecho_post.limit_last, hlimx1, hlimx]
                  sent4 := by show qx.sent4 = q.sent4; rw [hqx]
                  errors6 := by show qx.errors6 = q.errors6; rw [hqx]
                  reasm_eq := by show qx.reasm = q.reasm; rw [hqx] }⟩
          by_cases hicmp_pos : s.host.icmp.len >= s.host.icmp.count
          · obtain ⟨settled⟩ := settle_owed_evolved hinv now t
            have hdeliv_settle : v4.deliver mem s.host now h { cast := cast, link := link } p =
                (if settled.ring.len >= settled.ring.count then ok (.Done, { s.host with icmp := settled.ring, now := settled.clock })
                 else echoK { s.host with icmp := settled.ring, now := settled.clock }) := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok, hcast_ours]
              simp only [hk8, ↓reduceIte, bind_ok, hc0_u, decide_true, Bool.true_and, hicmp_pos]
              have hsr : Host.settle_owed mem s.host now = ok { s.host with icmp := settled.ring, now := settled.clock } := settled.run
              rw [hsr, bind_ok]
            have hn_ge : s.host.now.val ≤ settled.clock.val := by
              by_cases hd : settled.drops = []
              · rw [(settled.none_dropped hd).1]
              · rw [settled.now_eq hd]; exact Nat.le_max_right _ _
            have hn_le : settled.clock.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := by
              by_cases hd : settled.drops = []
              · rw [(settled.none_dropped hd).1]; exact Nat.le_max_right _ _
              · rw [settled.now_eq hd]
            by_cases hpos1 : settled.ring.len >= settled.ring.count
            · have hcp : 0 < settled.ring.count.val := settled.inv.owed.count_pos
              have hge1 : settled.ring.count.val ≤ settled.ring.len.val := hpos1
              have hpos1' : 0 < settled.ring.len.val := by omega
              refine ⟨.Done, { s.host with icmp := settled.ring, now := settled.clock },
                { run := by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte]
                  outcome := ⟨settled.drops, settled.state, settled.runs, settled.stateEq, Or.inr {
                    arrival_done := rfl, limit_last := rfl, icmp_protocol := hp1v
                    left_owed := by obtain ⟨e, a0, o, h1, h2, h3⟩ := settled.ring_eq; exact ⟨e, a0, o, settled.ring, h1, h2, h3, by scalar_tac⟩
                    owed_left := fun hnil => by
                      have := settled.inv.owed.frames_len; rw [hnil] at this; simp only [List.length_nil] at this; scalar_tac
                    inv := settled.inv, no_stale := fun h => by rw [settled.stateEq]; exact h
                    none_dropped := fun hd => by obtain ⟨hc, hr⟩ := settled.none_dropped hd; rw [hc, hr]
                    now_ticked := settled.now_eq }⟩ }⟩
            · have hlen0 : settled.ring.len.val < settled.ring.count.val := by
                have : ¬ (settled.ring.count.val ≤ settled.ring.len.val) := hpos1; omega
              have hcnt_eq : settled.ring.count = s.host.icmp.count := by
                apply UScalar.eq_of_val_eq
                have h1 := settled.inv.ringFrozen; have h2 := hinv.ringFrozen
                rw [settled.stateEq] at h1; exact h1.symm.trans h2
              obtain ⟨h', sg4, ev, q1, hk, hst⟩ :=
                hecho_from { s.host with icmp := settled.ring, now := settled.clock } settled.state
                  settled.inv hlen0 hcnt_eq rfl rfl settled.stateEq hn_ge hn_le
              exact ⟨.Done, h', ⟨by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte]; exact hk,
                ⟨settled.drops, settled.state, settled.runs, settled.stateEq, Or.inl ⟨sg4, ev, q1, hst settled.drops⟩⟩⟩⟩
          · have hicmp0 : s.host.icmp.len.val < s.host.icmp.count.val := by
              have : ¬ (s.host.icmp.count.val ≤ s.host.icmp.len.val) := hicmp_pos; omega
            obtain ⟨h', sg4, ev, q1, hk, hst⟩ :=
              hecho_from s.host q hinv hicmp0 rfl rfl rfl (by cases q; rfl) (le_refl _) (Nat.le_max_right _ _)
            exact ⟨.Done, h', ⟨by
                rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hkind_op, bind_ok, hcode_op, bind_ok, hcast_ours]
                simp only [hk8, ↓reduceIte, bind_ok, hc0_u, decide_true, Bool.true_and, hicmp_pos]; exact hk,
              ⟨[], q, .nil rfl, rfl, Or.inl ⟨sg4, ev, q1, hst []⟩⟩⟩⟩
        · have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) := by
            rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hkind_op, bind_ok, hcode_op, bind_ok]
            cases hcc : cast with
            | Not => exact absurd hcc hcast_ne
            | Acquiring => exact absurd hcc hcast_acq
            | Broadcast | Multicast => simp [hk8]
            | Ours => have hcne : code ≠ 0#u8 := fun e => hcond8 ⟨e, hcc⟩; simp [hk8, hcne]
          have hans := answer4_echo_discard c e4 e6 g4 g6 q t link p h cast hdst hcast_ne hcast_acq hbc hmc
            code hbt1 h8 d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c ht8 hcond8
          exact ⟨.Done, host1, ⟨hdeliv_ok,
            ⟨[], q, .nil rfl, rfl, Or.inl ⟨none, .icmp4 t (wire p.val) (castOf link) .none .discard [], q, {
              not_reconfig := by simp [Whole.Ev.Reconfig]
              route_ok := fun _ h => by cases h
              step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none
                answer := hans, rerouted := rerouted_refl _ _ _
                state_eq := by cases q; simp [RfcFormIpReading.ipHostChoices] }
              below := rfl, above := rfl, up := rfl, down := rfl, time := Or.inr ⟨rfl, hnow1_max⟩
              inv := hinv1, no_stale := hno_stale1, limit_last := by rw [hlim1_eq], sent4 := rfl, errors6 := rfl, reasm_eq := rfl }⟩⟩⟩⟩
      · by_cases hk5 : kind = 5#u8
        · have ht5 : byteAt (payload4 (wire p.val)) 0 = 5 := by rw [hbt0, hk5]; rfl
          have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
            refine RecvIcmp4QuotedFields.none_of fun hq => ?_
            have heq4 := hq.error_quote
            rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
          have hredir_from : ∀ (hx : IpHostV4Del R MB) (qx : Whole.State),
              IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := hx } qx →
              hx.icmp.len.val = 0 → hx.limit.last = s.host.limit.last →
              redirOf hx = redirOf s.host → qx = { q with owed := qx.owed } →
              s.host.now.val ≤ hx.now.val → hx.now.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
              ∃ h' sg4 ev q1, redirK hx = ok (.Done, h') ∧
                ∀ drops, V4DeliverStepEvolved c e4 e6 r4 r6 g4 g6 s q qx drops now t link p .Done h' sg4 ev q1 := by
            intro hx qx hinvx hlenx hlimx hredx hqx hge hle
            obtain ⟨effx, hx1, hts, hnowx1, heffx, _, _, hlimx1, _, hicmpx1, hredx1, hinvx1⟩ :=
              tick_and_set_now4_keep hinvx now
            have heffx' : effx.val = max (min now.val (U64.max - 1)) s.host.now.val := by
              change effx.val = max (min now.val (U64.max - 1)) hx.now.val at heffx; omega
            have hnsx1 : r4 = [] ∨ NoStaleRoute4 (redirOf hx1) qx.paths := by rw [hredx1, hredx, hqx]; exact hns
            have hqx_owed_nil : qx.owed = [] := List.eq_nil_of_length_eq_zero (by rw [hinvx1.owed.frames_len, hicmpx1]; exact hlenx)
            obtain ⟨h', act, st', owed', sg4, hred⟩ :=
              v4_handle_redirect_evolved (plain4 := plain4) hinvx1 hnsx1 (Or.inr (Or.inl hqx_owed_nil))
                (wire p.val) hwf hwh hclean hp1v (castOf link) haddr d_m hdm hdm_pay h.source hsrc msg hmsg_w h8m hcv ht5 t
            exact ⟨h', sg4, .icmp4 t (wire p.val) (castOf link) .none act [], { qx with paths := st', owed := owed' },
              by dsimp only [redirK]; rw [htick_assoc hx _, hts, bind_tc_ok, hred.run, bind_ok],
              fun _ =>
              { not_reconfig := by simp [Whole.Ev.Reconfig]
                route_ok := fun gw hgw => by rw [← heffx', ← hnowx1]; exact hred.route_ok gw hgw
                step := StepIcmp4Facts.step (paths := st') (owed' := owed') {
                  icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none
                  answer := hred.answer, rerouted := hred.rerouted
                  state_eq := by simp [RfcFormIpReading.ipHostChoices] }
                below := rfl, above := rfl, up := rfl, down := rfl
                time := Or.inr ⟨rfl, by rw [hred.now_kept, hnowx1, heffx']⟩
                inv := hred.inv, no_stale := fun h => hred.no_stale (by rw [hredx1, hredx, hqx]; exact h)
                limit_last := by rw [hred.limit_last, hlimx1, hlimx]
                sent4 := by show qx.sent4 = q.sent4; rw [hqx]
                errors6 := by show qx.errors6 = q.errors6; rw [hqx]
                reasm_eq := by show qx.reasm = q.reasm; rw [hqx] }⟩
          by_cases hicmp_pos : s.host.icmp.len > 0#usize
          · obtain ⟨settled⟩ := settle_owed_evolved hinv now t
            have hdeliv_settle : v4.deliver mem s.host now h { cast := cast, link := link } p =
                (if settled.ring.len > 0#usize then ok (.Done, { s.host with icmp := settled.ring, now := settled.clock })
                 else redirK { s.host with icmp := settled.ring, now := settled.clock }) := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok]
              have hsr : Host.settle_owed mem s.host now = ok { s.host with icmp := settled.ring, now := settled.clock } := settled.run
              have hne8 : ¬ (kind = 8#u8) := hk8
              conv_lhs => simp only [hne8, hk5, hicmp_pos, ↓reduceIte, hsr, bind_ok]
              rfl
            have hn_ge : s.host.now.val ≤ settled.clock.val := by
              by_cases hd : settled.drops = []
              · rw [(settled.none_dropped hd).1]
              · rw [settled.now_eq hd]; exact Nat.le_max_right _ _
            have hn_le : settled.clock.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := by
              by_cases hd : settled.drops = []
              · rw [(settled.none_dropped hd).1]; exact Nat.le_max_right _ _
              · rw [settled.now_eq hd]
            by_cases hpos1 : settled.ring.len > 0#usize
            · refine ⟨.Done, { s.host with icmp := settled.ring, now := settled.clock },
                { run := by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte]
                  outcome := ⟨settled.drops, settled.state, settled.runs, settled.stateEq, Or.inr {
                    arrival_done := rfl, limit_last := rfl, icmp_protocol := hp1v
                    left_owed := by obtain ⟨e, a0, o, h1, h2, h3⟩ := settled.ring_eq; exact ⟨e, a0, o, settled.ring, h1, h2, h3, by scalar_tac⟩
                    owed_left := fun hnil => by
                      have := settled.inv.owed.frames_len; rw [hnil] at this; simp only [List.length_nil] at this; scalar_tac
                    inv := settled.inv, no_stale := fun h => by rw [settled.stateEq]; exact h
                    none_dropped := fun hd => by obtain ⟨hc, hr⟩ := settled.none_dropped hd; rw [hc, hr]
                    now_ticked := settled.now_eq }⟩ }⟩
            · have hlen0 : settled.ring.len.val = 0 := by have : ¬ (0 < settled.ring.len.val) := hpos1; omega
              obtain ⟨h', sg4, ev, q1, hk, hst⟩ :=
                hredir_from { s.host with icmp := settled.ring, now := settled.clock } settled.state
                  settled.inv hlen0 rfl rfl settled.stateEq hn_ge hn_le
              exact ⟨.Done, h', ⟨by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte]; exact hk,
                ⟨settled.drops, settled.state, settled.runs, settled.stateEq, Or.inl ⟨sg4, ev, q1, hst settled.drops⟩⟩⟩⟩
          · have hicmp0 : s.host.icmp.len.val = 0 := by scalar_tac
            obtain ⟨h', sg4, ev, q1, hk, hst⟩ :=
              hredir_from s.host q hinv hicmp0 rfl rfl (by cases q; rfl) (le_refl _) (Nat.le_max_right _ _)
            exact ⟨.Done, h', ⟨by
                rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hkind_op, bind_ok, hcode_op, bind_ok]; simp only [↓reduceIte, hk5, hicmp_pos]; exact hk,
              ⟨[], q, .nil rfl, rfl, Or.inl ⟨sg4, ev, q1, hst []⟩⟩⟩⟩
        · by_cases hkerr : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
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
              (quoted_spec mem c e4 e6 g4 g6 hinv.cfgOk host1 s4_1 hs4_1 hs4le_1 hs4eq_1 h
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
              exact ⟨.Done, host1, ⟨by
                  rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hkind_op, bind_ok, hcode_op, bind_ok]; simp only [hk8, ↓reduceIte, hk5, hcond_f, Bool.false_eq_true]
                  change (do let out ← v4.quoted mem host1 h { cast := cast, link := link } p; match out with
                    | none => ok (fictionet_core.layer.Arrival.Done, host1)
                    | some e => ok (fictionet_core.layer.Arrival.Up e, host1)) = _; simp only [hou, bind_tc_ok],
                ⟨[], q, .nil rfl, rfl, Or.inl ⟨none, .icmp4 t (wire p.val) (castOf link) .none act [], q, {
                  not_reconfig := by simp [Whole.Ev.Reconfig]
                  route_ok := fun _ h => by cases h
                  step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                    icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none
                    answer := hans, rerouted := rerouted_refl _ _ _
                    state_eq := by cases q; simp [RfcFormIpReading.ipHostChoices] }
                  below := rfl, above := rfl, up := rfl, down := rfl, time := Or.inr ⟨rfl, hnow1_max⟩
                  inv := hinv1, no_stale := hno_stale1, limit_last := by rw [hlim1_eq], sent4 := rfl, errors6 := rfl, reasm_eq := rfl }⟩⟩⟩⟩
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
              exact ⟨.Up u, host1, ⟨by
                  rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hkind_op, bind_ok, hcode_op, bind_ok]; simp only [hk8, ↓reduceIte, hk5, hcond_f, Bool.false_eq_true]
                  change (do let out ← v4.quoted mem host1 h { cast := cast, link := link } p; match out with
                    | none => ok (fictionet_core.layer.Arrival.Done, host1)
                    | some e => ok (fictionet_core.layer.Arrival.Up e, host1)) = _; simp only [hou, bind_tc_ok],
                ⟨[], q, .nil rfl, rfl, Or.inl ⟨none, .icmp4 t (wire p.val) (castOf link)
                    (.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))) act [], q, {
                  not_reconfig := by simp [Whole.Ev.Reconfig]
                  route_ok := fun _ h => by cases h
                  step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                    icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_err
                    answer := hans, rerouted := rerouted_refl _ _ _
                    state_eq := by cases q; simp [RfcFormIpReading.ipHostChoices] }
                  below := rfl, above := rfl
                  up := ⟨_, rfl, hqu.read, fun _ _ heq => by rw [heq] at hqu; exact False.elim hqu.read⟩
                  down := rfl, time := Or.inr ⟨rfl, hnow1_max⟩
                  inv := hinv1, no_stale := hno_stale1, limit_last := by rw [hlim1_eq], sent4 := rfl, errors6 := rfl, reasm_eq := rfl }⟩⟩⟩⟩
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
            exact ⟨.Done, host1, ⟨by
                rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hkind_op, bind_ok, hcode_op, bind_ok]; simp only [hk8, ↓reduceIte, hk5, hcond_t],
              ⟨[], q, .nil rfl, rfl, Or.inl ⟨none, .icmp4 t (wire p.val) (castOf link) .none act [], q, {
                not_reconfig := by simp [Whole.Ev.Reconfig]
                route_ok := fun _ h => by cases h
                step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                  icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none
                  answer := hans, rerouted := rerouted_refl _ _ _
                  state_eq := by cases q; simp [RfcFormIpReading.ipHostChoices] }
                below := rfl, above := rfl, up := rfl, down := rfl, time := Or.inr ⟨rfl, hnow1_max⟩
                inv := hinv1, no_stale := hno_stale1, limit_last := by rw [hlim1_eq], sent4 := rfl, errors6 := rfl, reasm_eq := rfl }⟩⟩⟩⟩
  · have hp1v : v4Protocol (wire p.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; rfl))
    obtain ⟨pkt, hpkt_op, hpkt_eq, _⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
          { «end» := h.total_len } ⦃ sl => sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hpkt_w : wire pkt.val = datagram4 (wire p.val) := by rw [hpkt_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
    obtain ⟨dg, hdgp⟩ := datagram_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq h cast link pkt
      (wire p.val) hwf hwh hp1v hpkt_w hhl htl hsrc hdst
      (by have taken := taken_ingress_spec p; rw [hot, WP.spec_ok] at taken; exact taken.1.tos_eq)
      hcast_ne hcast_acq haddr hours hbc
    obtain ⟨spec_d, ifaces, hrecv⟩ := hdgp.received
    exact ⟨.Up (.Upward (.Transport h.protocol dg)), s.host, {
      run := by unfold v4.deliver; simp only [hicmp_n, hp1, ↓reduceIte, hpkt_op, bind_ok]; rw [hdgp.run, bind_ok]
      outcome := ⟨[], q, .nil rfl, rfl, Or.inl ⟨none, .recv4 (wire p.val) (castOf link) (.transport (v4Protocol (wire p.val))
          (received4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) spec_d ifaces)), q, {
        not_reconfig := by simp [Whole.Ev.Reconfig]
        route_ok := fun _ h => by cases h
        step := ⟨Or.inl ⟨allowed, Or.inl (Recv4TransportFields.spec {
          accepted := hacc, protocol_eq := rfl, protocol_ne_icmp := hp1v
          upper := by simp [hostConfigWithStatic, hostOf, RfcFormIpReading.ipHostOf, hp1v], dest_spec := spec_d
          interfaces := ifaces, spec_dest := hrecv.spec_dest, interface_addresses := hrecv.interface_addresses
          received := rfl }), fun h => hp1v h.left, fun h => absurd hwh h.right.right.right⟩, rfl⟩
        below := rfl, above := rfl
        up := ⟨_, rfl, ⟨hpr, hrecv.read⟩, fun _ _ heq => by
          injection heq with heq; injection heq with _ heq; subst heq
          have htl20 : 20 ≤ v4TotalLength (wire p.val) := by have := hwf.fields.ihl_ge_5; have := hwf.fields.header_le_total; omega
          have hlen_dg : dg.packet.length = v4TotalLength (wire p.val) := by rw [hdgp.packet_eq]; omega
          have hv4_dg : byteAt (wire dg.packet.val) 0 / 16 = 4 := by
            rw [hdgp.packet_eq, hpkt_w]; unfold datagram4 byteAt; rw [List.getElem?_take_of_lt (by omega)]; exact hwf.fields.version_4
          exact ⟨by omega, hv4_dg⟩⟩
        down := rfl, time := Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
        inv := hinv, no_stale := id, limit_last := rfl, sent4 := rfl, errors6 := rfl, reasm_eq := rfl }⟩⟩ }⟩

end EvolvedV4Deliver

#print axioms v4_deliver_evolved

end StackGlue.Poll
