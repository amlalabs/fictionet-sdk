import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Wire.EmitDad
import LinkLayer.Lemmas.Nd.Wire.EmitNs
import LinkLayer.Lemmas.Nd.Wire.Header
import LinkLayer.Lemmas.Nd.Core.NextDue.Scheduling
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.PlainFrame
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Record.Clause.Sender
import Library
import LinkLayer.Inv.State.DeferredNowFresh
import LinkLayer.Effect.Constants
import LinkWire.Constants

/-! # Link layer ND wire encoding, on-demand ND emission, and IPv6 send path

This file: `na_writable_dst_ok`, `unresolvedCount_remove_le`, `owed_na_emit_spec`, `dad_refused_spec`, `write_nd_ready_spec`, `wrapping6_loop_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdWire

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `ndwire.writable` for a Neighbor Advertisement guarantees the destination is neither
unspecified, loopback, nor multicast when `solicited = true`. -/
theorem na_writable_dst_ok (out : ndwire.NdOut) (link : Std.Array U8 6#usize)
    (router solicited override : Bool) (target : U128)
    (hhdr : out.header = .NeighborAdvertisement router solicited override target)
    (hw : ndwire.writable out link = ok true) :
    out.destination ≠ 0#u128 ∧
    out.destination ≠ 1#u128 ∧
    (solicited = true → _root_.Link.Nd.isMulticast (ip6Of out.destination) = false) := by
  obtain ⟨arr, len, sl, option_slice_post⟩ := option_slice_spec out link
  have hoop := option_slice_post.run
  have hsl := option_slice_post.sliced
  let env : fictionet_proto_link.ndp.Envelope :=
    { source := out.source, destination := out.destination,
      hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
      extension_length := 0#usize, security_overhead := 0#usize,
      checksum_destination := none }
  let ip : _root_.Link.Nd.IpFields :=
    ⟨ip6Of out.source, ip6Of out.destination, 255, [], 0, none⟩
  have hinv_wire : (_root_.Link.toWire ∘ _root_.Link.ofWire) = id := by
    funext x; cases x; rfl
  obtain ⟨r, hr, hrspec⟩ := LinkNdEncode.put_message_refines env out.header sl ip
    (ip6Of_eq_ip6 _) (ip6Of_eq_ip6 _) (by simp [ip, env, LinkWire.hop_limit_eq])
    (by simp [ip, env, ip6Of_toList, bytes16, List.map_map, hinv_wire])
    (by simp [ip, LinkNdChecksum.destination, env, _root_.Link.Nd.IpFields.pseudoDestination,
      ip6Of_toList, bytes16, List.map_map, hinv_wire])
  have hr' : fictionet_proto_link.ndp.PutMessage.new
      { source := out.source, destination := out.destination,
        hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
        extension_length := 0#usize, security_overhead := 0#usize,
        checksum_destination := none } out.header sl = ok r := hr
  unfold ndwire.writable ndwire.sent_envelope at hw
  rw [hoop, bind_pair_ok, Std.bind_ok, hsl, Std.bind_ok, hr', Std.bind_ok] at hw
  cases r with
  | Err _ => simp [core.result.Result.is_ok] at hw
  | Ok pm =>
    obtain ⟨-, -, hav, hsent, -⟩ := hrspec
    have h01 : out.destination ≠ 0#u128 ∧ out.destination ≠ 1#u128 := by
      unfold fictionet_proto_link.ndp.sent_header at hsent
      simp only [env] at hsent
      by_cases h0 : out.destination = 0#u128
      · simp [h0] at hsent
      · by_cases h1 : out.destination = 1#u128
        · simp [h1] at hsent
        · exact ⟨h0, h1⟩
    refine ⟨h01.1, h01.2, fun hsol => ?_⟩
    rw [hhdr] at hav
    exact hav.2 hsol

/-- What `owed_na_emit_spec` gives about `s'`, `outBuf'`, `sol`, `reply`, `opts`, `ip`, `icmp`, `r`, `q'`. -/
structure OwedNaEmitSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (ready : Usize) (outBuf : Slice U8) (out : ndwire.NdOut) (s' : lm.State) (outBuf' : Aeneas.Std.Slice Aeneas.Std.U8) (sol : _root_.Link.Calls.Solicited) (reply : _root_.Link.Nd.Host.Reply) (opts : List _root_.Link.Nd.RawOption) (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes) (r : _root_.Link.Eth.Request) (q' : _root_.Link.Calls.State) : Prop where
  pop : fictionet_layer_link.Link.pop_owed lm.mem s ready = ok (.Nd out, s')
  writable : ndwire.writable out s.address = ok true
  write : (do
      let out1 ← write_header outBuf out.to s.address IPV6
      let (sl, back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER }
      let sl1 ← ndwire.write out s.address sl
      ok (back sl1)) = ok outBuf'
  out_len : outBuf'.val.length = outBuf.val.length
  step : _root_.Link.Calls.Step c q
      (.na s.now.val sol reply opts ip icmp r (outBuf'.val.map _root_.Link.ofWire)) q'
  inv : StateInv c s' q'

/-- Emitting a queued ND NA (`Owed.Nd out`) popped at offset `ready`:
proves `ndwire.writable out s.address = ok true`, writes the Ethernet + IPv6 + ND NA frame into
`outBuf` of length `14 + packet_len out`, steps `Link.Calls.Step c q (.na s.now.val sol ...) q'`,
and preserves `StateInv c s' q'`. -/
theorem owed_na_emit_spec
    {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (ready : Usize) (outBuf : Slice U8)
    (hready : ready.val < s.owed_len.val)
    (out : ndwire.NdOut)
    (hitem : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[ready.val]? = some (.Nd out))
    (hanycast : ∀ t0 : U64, out.anycast_at = .At t0 →
      s.now.val ≤ t0.val + 1000 ∨ LinkEffect.deferredBefore s s.now = true)
    (hlen : ∃ pl, ndwire.packet_len out = ok pl ∧ outBuf.val.length = 14 + pl.val) :
    ∃ s' outBuf' sol reply opts ip icmp r q', OwedNaEmitSpecPost c s q ready outBuf out s' outBuf' sol reply opts ip icmp r q' := by
  obtain ⟨item, s', pop_owed_post⟩ :=
    pop_owed_spec s ready inv.owed_start_lt inv.owed_len_le hready
  have hpop := pop_owed_post.run
  have hs'_st := pop_owed_post.owed_start_lt
  have hs'_len := pop_owed_post.owed_len_dec
  have hs'_eq := pop_owed_post.frame
  have hsplit := pop_owed_post.split
  have hring' := pop_owed_post.ring
  have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by
    simp [ringElems]
  have hitem_eq : item = .Nd out := by
    have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[ready.val]? = some item := by
      have h1 := congrArg (fun l => l[ready.val]?) hsplit
      have ht : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take ready.val).length = ready.val := by
        rw [List.length_take, hrl]; omega
      rw [List.getElem?_append_right (by omega), ht, Nat.sub_self] at h1
      simpa using h1
    rw [hitem] at hget
    exact (Option.some.inj hget).symm
  subst hitem_eq
  let preOwed := (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take ready.val
  let postOwed := (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (ready.val + 1)
  have hsplit' : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
      preOwed ++ .Nd out :: postOwed := hsplit
  have hring'' : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      preOwed ++ postOwed := hring'
  -- Extract matching `sol ∈ live` from `inv.owed_nd_rel`
  obtain ⟨dropped, live, howedNa, hdropped, hlive⟩ := inv.owed_nd_rel
  rw [hsplit', owedNds_remove_nd] at hlive
  obtain ⟨live1, sol, live2, forall₂_split_cons_post⟩ := forall₂_split_cons hlive
  have hlive_eq := forall₂_split_cons_post.split
  have hrel := forall₂_split_cons_post.rel
  have hlive' := forall₂_split_cons_post.forall2
  -- Unpack `NdNaRel`
  have hsol_rec := hrel.received_le
  obtain ⟨target, htarget_ip6, hout_hdr, hout_src⟩ := hrel.header_source
  have hout_dst := hrel.destination_eq
  have hout_opt := hrel.option_eq
  have hout_tl := hrel.reply_link_ok
  have hcache_agree := hrel.cache_agree
  have hout_any := hrel.anycast_at_ok
  have hsol_ass := hrel.target_assigned
  have hsol_nm := hrel.target_nonmcast
  have hsol_nu := hrel.target_nonzero
  have hsol_nl := hrel.src_nonloopback
  have hsol_nsm := hrel.src_nonmcast
  have hsol_ty := hrel.icmp_type
  have hsol_cb := hrel.icmp_valid
  have hsol_tgt := hrel.icmp_target
  let anyc := q.nd.own.any fun o => o.address == sol.target && o.anycast
  let rep := _root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target anyc false true
  -- Destination properties from `NdNaRel`'s non-loopback / non-multicast `sol.ip.src`
  have hrep_dst : rep.destination =
      if _root_.Link.Nd.isUnspecified sol.ip.src then _root_.Link.Nd.allNodes else sol.ip.src := by
    cases hu : _root_.Link.Nd.isUnspecified sol.ip.src
    · have hne : sol.ip.src ≠ _root_.Link.Nd.unspecified := fun e => by rw [e] at hu; revert hu; decide
      simp [rep, _root_.Link.Nd.Host.naReply, hne]
    · have heq : sol.ip.src = _root_.Link.Nd.unspecified := (isUnspecified_eq_iff _).mp hu
      simp [rep, _root_.Link.Nd.Host.naReply, heq]
  have hrep_sol : rep.solicited = !_root_.Link.Nd.isUnspecified sol.ip.src := by
    cases hu : _root_.Link.Nd.isUnspecified sol.ip.src
    · have hne : sol.ip.src ≠ _root_.Link.Nd.unspecified := fun e => by rw [e] at hu; revert hu; decide
      simp [rep, _root_.Link.Nd.Host.naReply, hne]
    · have heq : sol.ip.src = _root_.Link.Nd.unspecified := (isUnspecified_eq_iff _).mp hu
      simp [rep, _root_.Link.Nd.Host.naReply, heq]
  have hdst_nu : _root_.Link.Nd.isUnspecified (ip6Of out.destination) = false := by
    rw [hout_dst, hrep_dst]
    cases hu : _root_.Link.Nd.isUnspecified sol.ip.src
    · simpa using hu
    · simp only [↓reduceIte]; decide
  have hdst_nl : _root_.Link.Nd.isLoopback (ip6Of out.destination) = false := by
    rw [hout_dst, hrep_dst]
    cases hu : _root_.Link.Nd.isUnspecified sol.ip.src
    · simpa using hsol_nl
    · simp only [↓reduceIte]; decide
  have hdst_msol : _root_.Link.Nd.isMulticast (ip6Of out.destination) = true → rep.solicited = false := by
    intro hm
    rw [hout_dst, hrep_dst] at hm
    rw [hrep_sol]
    cases hu : _root_.Link.Nd.isUnspecified sol.ip.src
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
      rw [hsol_nsm] at hm; cases hm
    · rfl
  -- Length check for `ndwire_write_eth_spec`
  obtain ⟨pl, hpl, hbuf_len⟩ := hlen
  obtain ⟨pl', ndwire_packet_len_post⟩ := ndwire_packet_len_spec out
  have hpl' := ndwire_packet_len_post.run
  have hplv := ndwire_packet_len_post.len_val
  rw [hpl] at hpl'; rw [ok.injEq] at hpl'; subst hpl'
  have houtBuf_len : outBuf.val.length =
      14 + 40 + (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out := by omega
  have hmcast_to : _root_.Link.Nd.isMulticast (ip6Of out.destination) = true →
      macOf out.to = _root_.Link.Nd.multicastMac (ip6Of out.destination) := by
    intro hm
    rw [hout_dst] at hm ⊢
    simp only [hm, ↓reduceIte] at hout_tl
    exact hout_tl.1
  have hk_opt : out.option = .Target →
      LinkNdEmitRfc.kindOf out.header = .neighborAdvertisement := by
    intro _; rw [hout_hdr]; rfl
  have hwf := sender_wellFormed inv
  have hsrc_ass : (q.nd.sender c).assigned (ip6Of out.source) := by
    change q.nd.assigned (ip6Of out.source) = true
    rw [hout_src, htarget_ip6]; exact hsol_ass
  have hsrc_wf := hwf.addresses_ok (ip6Of out.source) (Or.inl hsrc_ass)
  have hnot_dad : ¬ (q.nd.sender c).dadInProgress sol.target := fun hd =>
    hwf.dad_unassigned sol.target hd hsol_ass
  have hmtu_fit : 40 + (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out ≤ (q.nd.sender c).linkMtu := by
    change 40 + (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out ≤ q.nd.vars.linkMtu
    rw [inv.vars_eq, hout_hdr]
    have := inv.mtu_bounds.1
    cases ho : out.option <;> simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen, ho] <;> omega
  have hrep_tlla_has : _root_.Link.Nd.hasOption (optRawList out s.address) _root_.Link.Nd.optTargetLinkAddr =
      rep.tlla.isSome := by
    have hout_opt' : out.option = if rep.tlla.isSome then .Target else .Nothing := hout_opt
    unfold optRawList
    rw [hout_opt']
    cases hts : rep.tlla.isSome <;> simp [_root_.Link.Nd.hasOption, _root_.Link.Nd.optTargetLinkAddr]
  have hspec_ok : WritePreconditions out s.address (q.nd.sender c) (.answers sol.ip sol.icmp) := by
    unfold WritePreconditions
    refine ⟨hdst_nu, hdst_nl, hsrc_wf.2.1, hmtu_fit, ?_⟩
    rw [hout_hdr]
    simp only [LinkNdEmitRfc.bodyOf, LinkNdEmitRfc.addr]
    have ht_eq : _root_.Link.Nd.ip6At ((Wire.beBytes 16 target.val).map _root_.Link.ofWire) 0 = sol.target :=
      htarget_ip6
    rw [ht_eq]
    refine ⟨hsrc_ass, by simp [_root_.Link.Nd.Host.naReply, _root_.Link.Calls.NdState.sender],
      hsol_nm, hdst_msol, hsol_ty, hsol_cb, ?_, ?_, hsol_tgt.symm, ?_, ?_, ?_, fun h => False.elim h⟩
    · rw [hout_dst, hrep_dst]
    · exact hrep_sol
    · left; rw [hsol_tgt]; exact hsol_ass
    · rw [hsol_tgt]; exact hnot_dad
    · intro _; rw [hrep_tlla_has]; simp [rep, _root_.Link.Nd.Host.naReply]
  have hwritable : ndwire.writable out s.address = ok true :=
    ndwire_writable_spec out s.address (q.nd.sender c) (.answers sol.ip sol.icmp) hwf
      (fun _ => by rw [← macOf_toList, ← inv.station_mac]; rfl) hk_opt hspec_ok
  obtain ⟨outBuf', icmp, r, hwrite, hbuf'_len, hrdst, hrsrc, hrtag, hencEth⟩ :=
    ndwire_write_eth_spec inv out outBuf (.answers sol.ip sol.icmp) s.address (fun _ => rfl) houtBuf_len hmcast_to hk_opt hspec_ok
  rw [hout_hdr] at hencEth
  simp only [LinkNdEmitRfc.bodyOf, LinkNdEmitRfc.addr] at hencEth
  have ht_eq : _root_.Link.Nd.ip6At ((Wire.beBytes 16 target.val).map _root_.Link.ofWire) 0 = sol.target :=
    htarget_ip6
  rw [ht_eq] at hencEth
  have hrep_target : rep.target = sol.target := rfl
  rw [← hrep_target] at hencEth
  -- Split `q.nd.owedNa` around `sol` via `howedNa : q.nd.owedNa.Perm (dropped ++ live)`
  have hsol_mem : sol ∈ q.nd.owedNa :=
    howedNa.mem_iff.mpr (by rw [hlive_eq]; simp)
  obtain ⟨preNa, postNa, hna_split⟩ := List.append_of_mem hsol_mem
  have hperm_post : (preNa ++ postNa).Perm (dropped ++ (live1 ++ live2)) := by
    have h1 : (sol :: (preNa ++ postNa)).Perm (preNa ++ sol :: postNa) := List.perm_middle.symm
    have h2 : (preNa ++ sol :: postNa).Perm ((dropped ++ live1) ++ sol :: live2) := by
      rw [← hna_split, List.append_assoc]; simpa [hlive_eq] using howedNa
    have h3 : ((dropped ++ live1) ++ sol :: live2).Perm (sol :: ((dropped ++ live1) ++ live2)) :=
      List.perm_middle
    have h4 : (sol :: (preNa ++ postNa)).Perm (sol :: (dropped ++ (live1 ++ live2))) := by
      rw [← List.append_assoc]; exact (h1.trans h2).trans h3
    exact h4.cons_inv
  -- Build `Step.na`
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q.at s.now.val with nd := { q.nd with owedNa := preNa ++ postNa, missedDeadline := m } }
  -- The reply answers the solicitation at any time from its receipt to
  -- the end of its window; past the window only when a deferral at the time
  -- before moved it (`NaAnswers`' second branch).
  have hans_at : ∀ tt, sol.received ≤ tt →
      ((q.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
        tt ≤ sol.received + _root_.Link.Nd.Host.maxAnycastDelayTime) →
      _root_.Link.Nd.Host.Answers false c.station.recog.station
        (fun a => q.nd.own.any fun o => o.address == a && o.anycast) (fun _ => false)
        [(sol.received, sol.ip.src, sol.ip.dst, sol.target)] [(tt, rep)] := by
    intro tt hle hwin
    refine ⟨id, Function.injective_id, fun i => ?_⟩
    fin_cases i
    refine ⟨hle, ?_, true, ?_⟩
    · intro ha
      simp only [Bool.or_false] at ha
      exact hwin ha
    · simp only [rep, anyc, inv.station_mac]; rfl
  have hanswers : _root_.Link.Calls.NaAnswers c q.nd sol s.now.val rep := by
    have hrec_now : sol.received ≤ s.now.val := by rw [← inv.clock_eq]; exact hsol_rec
    by_cases hwin : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
        s.now.val ≤ sol.received + _root_.Link.Nd.Host.maxAnycastDelayTime
    · exact Or.inl (hans_at _ hrec_now hwin)
    · have ha' : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true :=
        Classical.byContradiction fun hna => hwin (fun ha => absurd ha hna)
      have hlate : sol.received + _root_.Link.Nd.Host.maxAnycastDelayTime < s.now.val :=
        Nat.lt_of_not_le fun hle => hwin (fun _ => hle)
      simp only [ndNaAnycastOf, ha', ↓reduceIte] at hout_any
      obtain ⟨t0, ht0_at, ht0_val⟩ := hout_any
      have hmax : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
      rcases hanycast t0 ht0_at with hle | hdb
      · exfalso; omega
      · refine Or.inr ⟨?_, hans_at _ (Nat.le_add_right _ _) (fun _ => le_refl _)⟩
        have hnow0 : s.now.val ≠ 0 := by omega
        have hrel_d := inv.deferrals_rel (s.now.val - 1) (by omega)
        simp only [LinkEffect.deferredBefore, ne_eq, hnow0, not_false_eq_true, decide_true,
          Bool.true_and] at hdb
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hrel_d hdb)
        exact ⟨b, hb, by omega, trivial⟩
  have hstep : _root_.Link.Calls.Step c q
      (.na s.now.val sol rep (optRawList out s.address)
        ⟨ip6Of out.source, ip6Of out.destination, 255, [], 0, none⟩ icmp r
        (outBuf'.val.map _root_.Link.ofWire)) q' := by
    refine LinkStep.na_iff.mpr ⟨preNa, postNa, m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, ipv6_on := inv.ipv6_enabled, owed_split := hna_split, missed := hm, answers := hanswers, encodes := hencEth, dst_eq := hout_dst, unicast_resolved := ?_, tlla := hrep_tlla_has, next := rfl }⟩
    · intro hnm
      simp only [inv.answerOnlyKnownNs_eq, ↓reduceIte]
      have hrm : sol.replyMac = some (macOf out.to) := by
        have htl := hout_tl
        rw [← hout_dst, hnm] at htl
        simpa using htl
      exact ⟨hrdst ▸ hrm, fun en mac hcache hreach hlink => hrdst.trans (hcache_agree hnm en mac hcache hreach hlink)⟩
  -- Preserve `StateInv c s' q'`
  have hinv' : StateInv c s' q' := by
    have hq_at : q.at s.now.val = q := state_at_self inv.clock_eq
    have hq'_eq : q' = { q with nd := { q.nd with owedNa := preNa ++ postNa, missedDeadline := m } } := by
      dsimp only [q']; rw [hq_at]
    rw [hq'_eq, hs'_eq]
    refine
      (LinkStateFrame.inv_frame inv [.owed, .owedStart, .owedLen] [.ndOwedNa, .ndMissedDeadline]
        (by frame_same [hs'_len])
        (by frame_same)
        (by
          state_frame_rest
          case owedStartLt =>
            exact hs'_st
          case owedLenLe =>
            dsimp only; rw [hs'_len]; have := inv.owed_len_le; omega
          case deferredNowFresh =>
            exact deferredNowFresh_remove inv.deferred_now_fresh rfl rfl rfl preOwed postOwed (.Nd out)
              hsplit' hring''
          case owedArpRel =>
            rw [hring'', ← owedArps_remove_nd preOwed postOwed out, ← hsplit']
            exact inv.owed_arp_rel
          case owedNdRel =>
            refine ⟨dropped, live1 ++ live2, hperm_post, fun x hx => ?_, ?_⟩
            · exact (hdropped x hx).imp_right (.imp_left fun hmd => hm.mpr (Or.inl hmd))
            · rw [hring'', owedNds, List.filterMap_append]
              exact hlive'.imp fun {o1 o2} h => by
                simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h))
  exact ⟨s', outBuf', sol, rep, optRawList out s.address, ⟨ip6Of out.source, ip6Of out.destination, 255, [], 0, none⟩, icmp, r, q', { pop := hpop,
                                                                                                                                      writable := hwritable,
                                                                                                                                      write := hwrite,
                                                                                                                                      out_len := hbuf'_len,
                                                                                                                                      step := hstep,
                                                                                                                                      inv := hinv' }⟩

/-- What `dad_refused_spec` gives about `s'`. -/
structure DadRefusedSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (idx : Usize) (o : nd.Own) (m : Bool) (s' : lm.State) : Prop where
  run : discovery.Link.dad_refused lm.mem s s.now idx = ok s'
  step_own : _root_.Link.Calls.StepOwn c q (.dadNs s.now.val (ip6Of o.address))
      { q with nd := { q.nd with
        dadRefused := fun x => if x = ip6Of o.address then some s.now.val else q.nd.dadRefused x
        missedDeadline := m } }
  inv : StateInv c s' { q with nd := { q.nd with
      dadRefused := fun x => if x = ip6Of o.address then some s.now.val else q.nd.dadRefused x
      missedDeadline := m } }
  frame : s' = { s with nd := { s.nd with own := s'.nd.own }, due := s'.due }
  own_set : ∃ dl : U64, s'.nd.own.val = s.nd.own.val.set idx.val { o with deadline := dl, refused := .At s.now }

/-- The layer below refused the DAD solicitation of the tentative address at
`idx`, which was ready at `s.now`: `dad_refused` keeps its count, notes the
refusal time and sets the next try `RetransTimer` later, as the reading's
refused `dadNs` says. -/
theorem dad_refused_spec
    {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (idx : Usize)
    (hidx : idx.val < s.nd.own_len.val) (o : nd.Own)
    (ho : s.nd.own.val[idx.val]? = some o)
    (hst : o.state = .Tentative)
    (hsent : o.dad.sent.val < s.nd.dad_transmits.val)
    (hrefused : dadRefusedPassed s.nd.retrans_ms s.now o)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) :
    ∃ s', DadRefusedSpecPost c s q idx o m s' := by
  have hsent0 : o.dad.sent.val = 0 := by
    have := inv.dad_one; rw [this] at hsent; simp at hsent; omega
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hle4 := inv.own_len_le
  have hdad_inv := inv.own_dad_inv idx.val hidx o ho hst
  have hdad0 := hdad_inv.unsent hsent0
  have href := inv.own_refused_inv idx.val hidx o ho hst
  have hrt : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
  have hq_at : q.at s.now.val = q := state_at_self inv.clock_eq
  have htest_o : q.nd.test (ip6Of o.address) = some ⟨o.dad.sent.val, 0⟩ :=
    LinkLayerNdCore.own_test_some inv idx.val hidx o ho hst
  obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
  obtain ⟨⟨tested, imback⟩, him, htested_eq, hback_eq⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.nd.own.to_slice idx (by simp [Slice.length, Array.val_to_slice, hown4]; omega))
  have htested_is_o : tested = o := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
    rw [ho] at h1
    have h2 : tested = s.nd.own.val[idx.val] := by simpa [Array.val_to_slice] using htested_eq
    rw [h2]; exact (Option.some.inj h1).symm
  rw [htested_is_o] at him
  let o' : nd.Own := { o with deadline := dl, refused := .At s.now }
  let s4 := imback o'
  have hs4_val : s4.val = s.nd.own.val.set idx.val o' := by
    dsimp only [s4]; rw [hback_eq]; simp [Array.val_to_slice]
  let ownArr' := arrayMutBack s.nd.own s4
  have hownArr'_val : ownArr'.val = s.nd.own.val.set idx.val o' := by
    dsimp only [ownArr']; rw [arrayMutBack_val _ _ (by rw [hs4_val, List.length_set, hown4]; simp), hs4_val]
  let s_mid : lm.State := { s with nd := { s.nd with own := ownArr' } }
  obtain ⟨due', hdue', hdue'_bound, -⟩ := LinkLayerNdCore.next_due_spec s_mid inv.own_len_le
  let s' : lm.State := { s with nd := { s.nd with own := ownArr' }, due := due' }
  have hrun : discovery.Link.dad_refused lm.mem s s.now idx = ok s' := by
    unfold discovery.Link.dad_refused
    simp only [lift, Std.bind_ok]
    rw [hdl, Std.bind_ok]
    rw [array_as_mut_eq, bind_pair_ok, him, bind_pair_ok, hdue', Std.bind_ok]
  refine ⟨s', hrun, ?_, ?_, rfl, dl, hownArr'_val⟩
  · -- the reading's refused `dadNs`
    refine LinkStepOwn.dadNs_iff.mpr ⟨⟨o.dad.sent.val, 0⟩, m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, ipv6_on := inv.ipv6_enabled, test_eq := htest_o, sent_lt := by rw [inv.transmits_eq]; exact hsent, due_le := ?_, missed := hm, next := by rw [hq_at] }⟩
    rw [hdad0.1]
    have hr1 := href.1
    cases hr : o.refused with
    | Never =>
      rw [hr] at hr1
      simp only [List.getLast?_nil, _root_.Link.Calls.NdState.dadRetryAt, hr1]
      exact max_le hdad_inv.started_le (Nat.zero_le _)
    | At t =>
      rw [hr] at hr1
      simp only [List.getLast?_nil, _root_.Link.Calls.NdState.dadRetryAt, hr1, hrt]
      exact max_le hdad_inv.started_le (hrefused t hr)
  · -- the invariant
    have inv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
    have htake : (ownArr'.val.take s.nd.own_len.val) =
        (s.nd.own.val.take s.nd.own_len.val).set idx.val o' := by
      rw [hownArr'_val, List.take_set]
    have ho_take : (s.nd.own.val.take s.nd.own_len.val)[idx.val]? = some o := by
      rw [List.getElem?_take_of_lt hidx]; exact ho
    have hL : (s.nd.own.val.take s.nd.own_len.val)[idx.val]'(by
        rw [List.length_take]; omega) = o :=
      Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ho_take)
    have hidx4 : idx.val < s.nd.own.val.length := by omega
    exact
      (LinkStateFrame.inv_frame inv_m [.due, .ndOwn] [.ndOwn, .ndDadRefused]
        (by frame_same)
        (by frame_same)
        (by
          state_frame_rest
          case owedNdRel => exact inv_m.owed_nd_rel
          case ownNonzero =>
            exact fun i hi x hx => by
                dsimp only [s'] at hi hx
                rw [hownArr'_val, List.getElem?_set] at hx
                by_cases heq : idx.val = i
                · subst heq
                  simp only [hidx4, ↓reduceIte, Option.some.injEq] at hx
                  subst hx; exact inv.own_nonzero idx.val hidx o ho
                · simp only [heq, ↓reduceIte] at hx
                  exact inv.own_nonzero i hi x hx
          case ownNodup =>
            dsimp only [s']
            rw [htake, List.map_set]
            have he : o'.address = ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[idx.val]'(by
                rw [List.length_map, List.length_take]; omega) := by
              rw [List.getElem_map, hL]
            rw [he, List.set_getElem_self]
            exact inv.own_nodup
          case ownEq =>
            dsimp only [s']
            rw [htake, inv.own_eq]
            exact (own_read_set_deadline _ idx.val o dl (.At s.now) ho_take).symm
          case dupsMem =>
            exact fun a => by
                dsimp only [s']
                rw [inv.dups_mem a, htake]
                constructor
                · rintro ⟨x, hx, hxd, hxa⟩
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                  by_cases hji : j = idx.val
                  · subst hji
                    have hmem := List.getElem_mem (l := (s.nd.own.val.take s.nd.own_len.val).set idx.val o')
                      (by rw [List.length_set]; exact hj)
                    rw [List.getElem_set_self] at hmem
                    rw [hL] at hxd hxa
                    exact ⟨o', hmem, hxd, hxa⟩
                  · refine ⟨_, List.getElem_mem (by rw [List.length_set]; exact hj), ?_, ?_⟩
                    · rw [List.getElem_set_ne (Ne.symm hji)]; exact hxd
                    · rw [List.getElem_set_ne (Ne.symm hji)]; exact hxa
                · rintro ⟨x, hx, hxd, hxa⟩
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                  rw [List.length_set] at hj
                  by_cases hji : j = idx.val
                  · subst hji
                    rw [List.getElem_set_self] at hxd hxa
                    exact ⟨_, List.getElem_mem hj, by rw [hL]; exact hxd, by rw [hL]; exact hxa⟩
                  · rw [List.getElem_set_ne (Ne.symm hji)] at hxd hxa
                    exact ⟨_, List.getElem_mem hj, hxd, hxa⟩
          case ownDadInv =>
            exact fun i hi x hx hxs => by
                dsimp only [s'] at hi hx ⊢
                rw [hownArr'_val, List.getElem?_set] at hx
                by_cases heq : idx.val = i
                · subst heq
                  simp only [hidx4, ↓reduceIte, Option.some.injEq] at hx
                  subst hx
                  refine { unicast := hdad_inv.unicast
                           sent_le := hdad_inv.sent_le
                           started_le := hdad_inv.started_le
                           unsent := fun _ => ⟨hdad0.1, ?_⟩
                           sent_once := fun h => by simp only [o'] at h; omega }
                  simp only [o', ownRetryAt]
                  rw [hdlv, Library.u64_saturating_add_val]
                  unfold activeAt
                  have := hdad_inv.started_le
                  omega
                · simp only [heq, ↓reduceIte] at hx
                  exact inv.own_dad_inv i hi x hx hxs
          case ownNonceInv =>
            exact fun i hi x hx hxs => by
                dsimp only [s'] at hi hx ⊢
                rw [hownArr'_val, List.getElem?_set] at hx
                by_cases heq : idx.val = i
                · subst heq
                  simp only [hidx4, ↓reduceIte, Option.some.injEq] at hx
                  subst hx
                  exact inv.own_nonce_inv idx.val hidx o ho hst
                · simp only [heq, ↓reduceIte] at hx
                  exact inv.own_nonce_inv i hi x hx hxs
          case ownRefusedInv =>
            exact fun i hi x hx hxs => by
                dsimp only [s'] at hi hx ⊢
                rw [hownArr'_val, List.getElem?_set] at hx
                by_cases heq : idx.val = i
                · subst heq
                  simp only [hidx4, ↓reduceIte, Option.some.injEq] at hx
                  subst hx
                  refine ⟨by simp [o'], fun t ht => ?_⟩
                  simp only [o', When.At.injEq] at ht; subst ht
                  exact ⟨hsent0, hdad_inv.started_le, le_refl _⟩
                · simp only [heq, ↓reduceIte] at hx
                  have hne : ip6Of x.address ≠ ip6Of o.address := fun e =>
                    inv.own_addr_ne hi hidx (Ne.symm heq) hx ho (ip6Of_inj e)
                  have h := LinkStateFrame.OwnFld.ofInv inv .ownRefusedInv i hi x hx hxs
                  exact ⟨by simpa [hne] using h.1, h.2⟩
          case dueBoundFld =>
            exact hdue'_bound))

/-- What `write_nd_ready_spec` gives about `s'`, `out'`, `ev`, `q'`. -/
structure WriteNdReadySpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (out : Slice U8) (len : Usize) (s' : lm.State) (out' : Aeneas.Std.Slice Aeneas.Std.U8) (ev : _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.write_nd_ready lm.mem s s.now out = ok (true, s', out')
  out_len : out'.val.length = len.val
  step : _root_.Link.Calls.Step c q ev q'
  below_out : (_root_.Link.Calls.rfc c).below ev = []
  above_out : (_root_.Link.Calls.rfc c).above ev = []
  up_out : (_root_.Link.Calls.rfc c).up ev = []
  down_out : (_root_.Link.Calls.rfc c).down ev = [.frame (out'.val.map _root_.Link.ofWire)]
  time : (_root_.Link.Calls.rfc c).time ev = some s.now.val
  plain : LinkLayerArp.PlainFrame ev
  inv : StateInv c s' q'

/-- Complete spec of `discovery.Link.write_nd_ready`: when `nd_ready_len s s.now = ok len` with
`len.val > 0` and `out.length = len.val`, writes the highest-priority ready ND frame (DAD NS,
neighbor NS, or RS), returns `ok (true, s', out')`, steps `Link.Calls.Step c q ev q'` with
`down = [.frame (out'.val.map Link.ofWire)]`, `below = []`, `above = []`, `up = []`,
`time = some s.now.val`, and preserves `StateInv c s' q'`. -/
theorem write_nd_ready_spec
    {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (out : Slice U8) (len : Usize)
    (hlen_ready : discovery.Link.nd_ready_len lm.mem s s.now = ok len)
    (hpos : 0 < len.val)
    (hbuf : out.val.length = len.val) :
    ∃ s' out' ev q', WriteNdReadySpecPost c s q out len s' out' ev q' := by
  obtain ⟨len', dad, ns, src, rs, hdad, hns, hsrc, hrs, hrl, -, hdad_l, hns_l, hrs_l, h0_l, -⟩ :=
    nd_ready_len_spec s s.now inv.own_len_le
  rw [hlen_ready] at hrl; rw [ok.injEq] at hrl; subst hrl
  obtain ⟨dad', hdad', hdad_le, hdad_found, -⟩ := ready_dad_spec s s.now inv.own_len_le
  rw [hdad] at hdad'; rw [ok.injEq] at hdad'; subst hdad'
  obtain ⟨ns', src', hsrc', hns', hns_le, hns_found, -⟩ := ready_ns_spec s s.now inv.own_len_le
  rw [hsrc] at hsrc'; rw [ok.injEq] at hsrc'; subst hsrc'
  rw [hns] at hns'; rw [ok.injEq] at hns'; subst hns'
  obtain ⟨rs', hrs', hrs_iff⟩ := ready_rs_spec s s.now
  rw [hrs] at hrs'; rw [ok.injEq] at hrs'; subst hrs'
  by_cases h1 : dad < s.nd.own_len
  · have h1v : dad.val < s.nd.own_len.val := by scalar_tac
    obtain ⟨o, ho, hst, hsent, -, hrefd⟩ := hdad_found h1v
    have hdad_len : len.val = if o.nonce = 0#u64 then 78 else 86 := hdad_l h1v o ho
    obtain ⟨s', out', opts, ip, icmp, r, q', hemit, hout'_len, hstep, hinv'⟩ :=
      emit_dad_spec inv dad out h1v o ho hst hsent hrefd (by rw [hbuf, hdad_len])
    refine ⟨s', out', .dadNs s.now.val (ip6Of o.address) opts ip icmp r (out'.val.map _root_.Link.ofWire),
      q', { run := ?_, out_len := by rw [hout'_len, ← hdad_len], step := hstep, below_out := rfl, above_out := rfl,
            up_out := rfl, down_out := rfl, time := rfl, plain := True.intro, inv := hinv' }⟩
    unfold discovery.Link.write_nd_ready
    rw [hdad, Std.bind_ok]
    simp only [h1, ↓reduceIte]
    rw [hemit, Std.bind_ok]
    rfl
  · have h1v : dad.val = s.nd.own_len.val := by
      have : ¬ dad.val < s.nd.own_len.val := fun h => h1 (by scalar_tac)
      omega
    by_cases h2 : ns < s.nd.cache.to_slice.len
    · have h2v : ns.val < s.nd.cache.val.length := by scalar_tac
      have h86 : len.val = 86 := hns_l h1v h2v
      obtain ⟨hsrc_nz, n, hn, hns_p⟩ := hns_found h2v
      obtain ⟨s', out', act, opts, ip, icmp, r, q', hemit, hout'_len, hstep, no_headers, hinv'⟩ :=
        emit_ns_spec inv ns out h2v n hn hns_p src hsrc hsrc_nz (by omega)
      refine ⟨s', out', .ns s.now.val (ip6Of n.address) act opts ip icmp r (out'.val.map _root_.Link.ofWire),
        q', { run := ?_, out_len := by omega, step := hstep, below_out := rfl, above_out := rfl,
              up_out := rfl, down_out := rfl, time := rfl, plain := no_headers, inv := hinv' }⟩
      unfold discovery.Link.write_nd_ready
      rw [hdad, Std.bind_ok]
      simp only [h1, ↓reduceIte, hns, Std.bind_ok, LinkLayerNdCore.cache_len_eq]
      simp only [h2, ↓reduceIte]
      rw [hemit, Std.bind_ok]
      rfl
    · have h2v : ns.val = s.nd.cache.val.length := by
        have : ¬ ns.val < s.nd.cache.val.length := fun h => h2 (by scalar_tac)
        omega
      cases hrs_val : rs
      · exfalso; have := h0_l h1v h2v hrs_val; omega
      · have hlen_rs : len.val = if src = 0#u128 then 62 else 70 := hrs_l h1v h2v hrs_val
        have hrs_p : rsReadyPred s s.now := hrs_iff.mp hrs_val
        obtain ⟨s', out', opts, ip, icmp, r, q', hemit, hout'_len, hstep, hinv'⟩ :=
          emit_rs_spec inv out hrs_p src hsrc (by omega)
        refine ⟨s', out', .rs s.now.val opts ip icmp r (out'.val.map _root_.Link.ofWire),
          q', { run := ?_, out_len := by omega, step := hstep, below_out := rfl, above_out := rfl,
                up_out := rfl, down_out := rfl, time := rfl, plain := True.intro, inv := hinv' }⟩
        unfold discovery.Link.write_nd_ready
        rw [hdad, Std.bind_ok]
        simp only [h1, ↓reduceIte, hns, Std.bind_ok, LinkLayerNdCore.cache_len_eq]
        simp only [h2, ↓reduceIte, hrs, hrs_val, Std.bind_ok]
        rw [hemit, Std.bind_ok]
        rfl

theorem wrapping6_loop_spec (out : Slice U8) (hlen : 14 ≤ out.val.length) :
    ∃ dst, Link.wrapping6_loop out 0#u128 0#usize = ok dst ∧
      ip6Of dst = _root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24 := by
  obtain ⟨dst, hloop, hdstv⟩ := wrapping6_loop_aux out 16 0#u128 0#usize (by decide) rfl (by decide)
  have h0u : (0#u128).val = 0 := rfl
  have h0s : (0#usize).val = 0 := rfl
  rw [h0u, h0s] at hdstv
  simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at hdstv
  refine ⟨dst, hloop, ?_⟩
  let bs : List U8 := (List.range 16).map fun k => out.val.getD (38 + k) 0#u8
  have hbs_len : bs.length = 16 := by simp [bs]
  have hbe : Wire.beBytes 16 dst.val = bs := by
    rw [hdstv]
    have h := Wire.beBytes_beNat bs
    rwa [hbs_len] at h
  apply Vector.ext
  intro j hj
  have h1 : (ip6Of dst)[j] = _root_.Link.ofWire (bs[j]'(by omega)) := by
    have hto := ip6Of_toList dst
    have h2 := congrArg (fun l => l[j]?) hto
    rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hj),
        bytes16, hbe, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [hbs_len]; exact hj),
        Option.map_some, Option.some.injEq] at h2
    simpa [Vector.getElem_toList] using h2
  rw [h1]
  have h2 : bs[j]'(by omega) = out.val.getD (38 + j) 0#u8 := by
    simp [bs]
  rw [h2]
  simp only [_root_.Link.Nd.ip6At, Vector.getElem_ofFn]
  by_cases hlt : 38 + j < out.val.length
  · have hlt2 : 24 + j < ((out.val.drop 14).map _root_.Link.ofWire).length := by
      rw [List.length_map, List.length_drop]; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt2,
        List.getElem_map, List.getElem_drop]
    congr 2; omega
  · have hge2 : ((out.val.drop 14).map _root_.Link.ofWire).length ≤ 24 + j := by
      rw [List.length_map, List.length_drop]; omega
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ hge2]
    rfl

/-- What `wrap_v6_eth_spec` gives about `out'`, `r`. -/
structure WrapV6EthSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize) (now : U64) (out : Slice U8) (s1 : lm.State) (qa : _root_.Link.Calls.State) (q1 : _root_.Link.Calls.State) (out' : Aeneas.Std.Slice Aeneas.Std.U8) (r : _root_.Link.Eth.Request) : Prop where
  run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap lm.mem s now rq out = ok (s1, out')
  len_eq : out'.length = out.length
  drop_eq : out'.val.drop 14 = out.val.drop 14
  step : _root_.Link.Calls.Step c qa
      (.send6 (max s.now.val (min now.val (U64.max - 1)))
        ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
        (ip6Of (core.num.U128.from_be_bytes a)) r
        ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0)) q1

theorem wrap_v6_eth_spec
    {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize)
    (hhop : rq.next_hop = .V6 a)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (hhdr : LinkEffect.headerAnswer lm.mem s rq = ok (.Now hd))
    (now : U64) (out : Slice U8)
    (hout_ge : hd.len.val ≤ out.length) (hout_eq : out.length - hd.len.val = rq.bytes.val)
    (s1 : lm.State) (qa q1 : _root_.Link.Calls.State) (m : Bool)
    (hwrap6 : Link.wrapping6 lm.mem s now (core.num.U128.from_be_bytes a) out = ok s1)
    (hs1_addr : s1.address = s.address)
    (hqa_clk : qa.arp.clock ≤ max s.now.val (min now.val (U64.max - 1)))
    (hqa_dis : qa.nd.ipv6Disabled = false)
    (hqa_pre : Sending6Pre q qa (ip6Of (core.num.U128.from_be_bytes a)) (max s.now.val (min now.val (U64.max - 1))))
    (hmissed : _root_.Link.Calls.missedAt c qa.nd (max s.now.val (min now.val (U64.max - 1))) m)
    (hq1 :
      let t := max s.now.val (min now.val (U64.max - 1))
      let hop := ip6Of (core.num.U128.from_be_bytes a)
      let dst := _root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24
      let qt := { qa.at t with nd := { qa.nd with missedDeadline := m } }
      let q_pre := if _root_.Link.Nd.isMulticast hop || _root_.Link.Nd.isMulticast dst ||
          _root_.Link.Nd.isUnspecified dst then qt
        else { qt with nd := { qt.nd with dest := qt.nd.dest.sent dst hop } }
      if _root_.Link.Nd.isMulticast hop then q1 = q_pre
      else ∀ en, qa.nd.cache hop = some en →
        let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
        q1 = { q_pre with nd := (q_pre.nd.setEntry t hop ns.1 false).act hop ns.2 }) :
    ∃ out' r, WrapV6EthSpecPost c s rq a now out s1 qa q1 out' r := by
  obtain ⟨o, header_v6_post⟩ := header_v6_spec inv rq a hhop
  have ho := header_v6_post.run
  have hnow := header_v6_post.now
  rw [hhdr, ok.injEq] at ho; subst ho
  obtain ⟨rfl, hrq_mtu, -, -, ⟨toMac, hdst⟩⟩ := hnow _ rfl
  have h14 : HEADER.val = 14 := by simp [LinkEffect.header_eq]
  have hout_ge14 : 14 ≤ out.length := by
    change HEADER.val ≤ out.length at hout_ge; omega
  have hout_sub : out.length - 14 = rq.bytes.val := by
    change out.length - HEADER.val = rq.bytes.val at hout_eq; omega
  have hmed : s.medium = Medium.Ethernet := inv.medium
  have hs_eth : ({ s with medium := Medium.Ethernet } : lm.State) = s := by
    cases s; simp only at hmed; subst hmed; rfl
  obtain ⟨out', hwh, hwhv, hwh_len⟩ := write_header_spec out toMac s.address IPV6 hout_ge14
  have hdst_send : Link.destination_for_send lm.mem s (.V6 a) = ok (some toMac, s) := by
    have hslot : Link.destination_slot lm.mem s (.V6 a) = ok (some toMac, core.num.Usize.MAX) := by
      unfold Link.destination at hdst
      obtain ⟨⟨o, slot⟩, eslot, ho⟩ := Library.bind_ok_inv hdst
      simp only [Std.uncurry_apply_pair, ok.injEq] at ho
      subst ho
      have hmax : slot = core.num.Usize.MAX := by
        unfold Link.destination_slot at eslot
        obtain ⟨bdis, _, eslot⟩ := Library.bind_ok_inv eslot
        by_cases hdis : bdis = true
        · rw [ite_eq_left hdis] at eslot
          exact (Prod.mk.inj (Result.ok_injective eslot)).2.symm
        · rw [ite_eq_right hdis] at eslot
          obtain ⟨b0, hb0, eslot⟩ := Library.bind_ok_inv eslot
          by_cases hff : b0 = 255#u8
          · rw [ite_eq_left hff] at eslot
            obtain ⟨b12, _, eslot⟩ := Library.bind_ok_inv eslot
            obtain ⟨b13, _, eslot⟩ := Library.bind_ok_inv eslot
            obtain ⟨b14, _, eslot⟩ := Library.bind_ok_inv eslot
            obtain ⟨b15, _, eslot⟩ := Library.bind_ok_inv eslot
            exact (Prod.mk.inj (Result.ok_injective eslot)).2.symm
          · rw [ite_eq_right hff] at eslot
            simp only [lift, Std.bind_ok] at eslot
            obtain ⟨lk, _, eslot⟩ := Library.bind_ok_inv eslot
            exact (Prod.mk.inj (Result.ok_injective eslot)).2.symm
      rw [hmax] at eslot
      exact eslot
    unfold Link.destination_for_send
    rw [hslot, Std.bind_ok]
    simp [Std.uncurry_apply_pair]
  have hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap lm.mem s now rq out = ok (s1, out') := by
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
    rw [hmed]
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hs_eth, hhop, hdst_send,
      Std.uncurry_apply_pair]
    unfold Link.wrap_resolved
    rw [hmed]
    simp [call_time_eq, wrapping6_callNow, hs_eth, hhop, lift, hwrap6, ether_type, hs1_addr, hwh]
  have hdrop14 : out'.val.drop 14 = out.val.drop 14 := by
    have hto6 : toMac.val.length = 6 := toMac.property
    have hsa6 : s.address.val.length = 6 := s.address.property
    have hbv2 : (core.num.U16.to_be_bytes IPV6).val.length = 2 := (core.num.U16.to_be_bytes IPV6).property
    rw [hwhv]
    have hhdr14 : (toMac.val ++ s.address.val ++ (core.num.U16.to_be_bytes IPV6).val).length = 14 := by
      simp [hto6, hsa6, hbv2]
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  let addr := core.num.U128.from_be_bytes a
  let hop := ip6Of addr
  let pkt := (out.val.drop 14).map _root_.Link.ofWire
  let pad := List.replicate (60 - out.length) (0 : UInt8)
  let r : _root_.Link.Eth.Request :=
    ⟨macOf toMac, c.station.recog.station, none, .typed _root_.Link.Eth.etherTypeIPv6 pkt⟩
  let wire := (out'.val.map _root_.Link.ofWire) ++ pad
  have hpkt_len : pkt.length = rq.bytes.val := by
    dsimp only [pkt]; rw [List.length_map, List.length_drop]
    simp only [Slice.length] at hout_ge14 hout_sub; omega
  have hto6 : toMac.val.length = 6 := toMac.property
  have hsa6 : s.address.val.length = 6 := s.address.property
  have hbv2 : (core.num.U16.to_be_bytes IPV6).val.length = 2 := (core.num.U16.to_be_bytes IPV6).property
  -- Prove `Eth.Encodes r wire`
  have heth_enc : _root_.Link.Eth.EncodesUpTo c.deviceMtu r wire := by
    have hhdr : _root_.Link.Eth.header r =
        (toMac.val ++ s.address.val ++ (core.num.U16.to_be_bytes IPV6).val).map _root_.Link.ofWire := by
      change _root_.Link.Eth.header ⟨macOf toMac, c.station.recog.station, none,
        .typed _root_.Link.Eth.etherTypeIPv6 pkt⟩ = _
      rw [ipv6_header_bytes, inv.station_mac, macOf_toList, macOf_toList]
      simp [List.map_append]
    have hframe : wire = _root_.Link.Eth.header r ++ r.body.data ++ pad := by
      dsimp only [wire, r, _root_.Link.Eth.Client.data, pkt]
      rw [hwhv, List.map_append, hhdr]
    have hmtu_le : s.nd.link_mtu.val ≤ c.deviceMtu := by
      rw [inv.device_mtu_eq]; exact inv.mtu_bounds.2
    have hpad_ok : _root_.Link.Eth.padLengthOk
        (if r.tag.isSome then 18 else 14) r.body.data.length pad.length := by
      unfold _root_.Link.Eth.padLengthOk
      have hmin : _root_.Link.Eth.minFrameNoFcs = 60 := rfl
      rw [hmin]
      simp only [r, _root_.Link.Eth.Client.data, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        pad, List.length_replicate, hpkt_len]
      have hout_len_eq : out.length = 14 + rq.bytes.val := by omega
      rw [hout_len_eq]
      by_cases h60 : 60 ≤ 14 + rq.bytes.val
      · left; omega
      · right; omega
    refine ⟨c.station.recog.station_individual, (fun _ h => by cases h), ?_,
      (fun _ _ h => by cases h), (fun _ h => by cases h), pad, hpad_ok, hframe⟩
    intro et d hd
    cases hd
    exact ⟨by decide, by decide, by omega⟩
  -- Prove `EthFrameOk hop r` and destination relation
  obtain ⟨om', hdst', hmcast_dst, hunicast_dst⟩ := destination_v6_spec s a (Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2)
  rw [hdst, ok.injEq] at hdst'; subst hdst'
  have hmcast_ok : _root_.Link.Nd.isMulticast hop = true → r.dst = _root_.Link.Nd.multicastMac hop := by
    intro hm
    have ha0 : a.val[0]'(by have h16 : a.val.length = 16 := a.property; omega) = 255#u8 :=
      (isMulticast_from_be_bytes a).mp hm
    obtain ⟨macArr, hsome, hmac⟩ := hmcast_dst ha0
    cases hsome
    exact hmac
  have hipv6_enc : _root_.Link.Nd.Ipv6EncodesUpTo c.deviceMtu q.nd.vars.linkMtu hop pkt r wire := by
    refine ⟨?_, ?_, rfl, ⟨⟨pkt, rfl⟩, rfl, hmcast_ok⟩, heth_enc⟩
    · rw [inv.vars_eq, inv.device_mtu_eq]; exact inv.mtu_bounds.2
    · rw [inv.vars_eq, hpkt_len]; exact hrq_mtu
  have ha0_ne_of : _root_.Link.Nd.isMulticast hop = false →
      a.val[0]'(by have h16 : a.val.length = 16 := a.property; omega) ≠ 255#u8 := by
    intro hmf hff
    have := (isMulticast_from_be_bytes a).mpr hff
    change _root_.Link.Nd.isMulticast hop = true at this
    rw [hmf] at this; cases this
  -- Assemble `Step.send6`
  refine ⟨out', r, { run := hrun, len_eq := hwh_len, drop_eq := hdrop14, step := ?_ }⟩
  refine LinkStep.send6_iff.mpr ⟨m, { clock_le := hqa_clk, ethernet := inv.bareIp_false, ipv6_on := hqa_dis, hop_eq := ip6Of_from_be_bytes a, reach_fresh := hqa_pre.2.2.2, src_eq := rfl, untagged := rfl, encodes := by rw [hqa_pre.1]; exact hipv6_enc, missed := hmissed, next := ?_ }⟩
  cases hm : _root_.Link.Nd.isMulticast (ip6Of (core.num.U128.from_be_bytes a)) with
  | true =>
    simp only [hm, ↓reduceIte] at hq1 ⊢
    exact hq1
  | false =>
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at hq1 ⊢
    have ha0_ne : a.val[0]'(by have h16 : a.val.length = 16 := a.property; omega) ≠ 255#u8 :=
      ha0_ne_of hm
    have hres_some : nd.Nd.resolved lm.mem s.nd (core.num.U128.from_be_bytes a) = ok (some toMac) := by
      rw [← hunicast_dst ha0_ne, hdst]
    obtain ⟨om'', hom'', hres_s, -⟩ := nd_resolved_spec s.nd (core.num.U128.from_be_bytes a)
    rw [hres_some, ok.injEq] at hom''; subst hom''
    obtain ⟨en, hen_ok, hen_ne_inc, hto_eq⟩ := hres_s toMac rfl
    obtain ⟨oe'', hoe'', hsome_en, -⟩ := nd_entry_spec s.nd (core.num.U128.from_be_bytes a)
    rw [hen_ok, ok.injEq] at hoe''; subst hoe''
    obtain ⟨haddr_nz, -⟩ := hsome_en en rfl
    have hcache_hop : q.nd.cache (ip6Of (core.num.U128.from_be_bytes a)) = some (readEntry en) := by
      exact nd_entry_stateInv inv (core.num.U128.from_be_bytes a) hen_ok haddr_nz
    have hreach_ne : (readEntry en).reach ≠ .incomplete := by
      cases hr : en.reach <;> simp [readEntry, readReach, hr] at hen_ne_inc ⊢
    have hlink_some : (readEntry en).linkAddr = some (macOf toMac) := by
      rw [hto_eq]; cases hr : en.reach <;> simp [readEntry, readReach, hr] at hen_ne_inc ⊢
    obtain ⟨e', hcache', hlink', hinc'⟩ := hqa_pre.2.2.1 _ hcache_hop
    exact ⟨e', macOf toMac, hcache', fun h => hreach_ne (hinc'.mp h), hlink'.trans hlink_some, rfl,
      hq1 e' hcache'⟩

end LinkLayerNdWire
