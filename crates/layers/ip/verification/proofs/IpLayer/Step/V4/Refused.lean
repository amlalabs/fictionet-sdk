import IpLayer.Top.Report4
import IpLayer.Top.Routed.PathRoom4
import IpLayer.Lemmas.GivenBack
import IpLayer.Top.Form.HandBack
import IpLayer.Lemmas.ReportDropRuns
import IpLayer.Lemmas.Id4.IdsOwe
import IpLayer.Lemmas.SpecFields.Accept4
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Lemmas.SpecFields.WireSpec
import IpLayer.Lemmas.V4.Refused
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Inv.IpInv.FrameTactic

/-! # IP layer proofs: V4 Refused

This file: `v4_refused_spec`, `v4_given_back`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- What `v4.refused` does with the datagram `p` a transport handed back, at the time of the host's clock: the host `h'` after
it, refining `handBack4` at `t` owing the frames `owe`. -/
structure V4RefusedPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (t : Nat) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (why : Refused)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owe : List StackBoundary.Frame)
    (left : Whole.State) (drops : List StackBoundary.Frame) : Prop where
  run : v4.refused mem s.host s.host.now cast false p why = ok h'
  prefix_run : Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
    (drops.map (Whole.Ev.outTooBig t)) left
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices left
        (.handBack4 t (wire p.val) (castOf cast)
          (match why with | .Protocol => .noTransport | .Port => .noPort) owe)
        { left with owed := left.owed ++ owe }
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { left with owed := left.owed ++ owe }
  limit_last : h'.limit.last = s.host.limit.last
  clock : h'.now = s.host.now
  ids : IpLayerId4.IdsOwe c left.owed (IpLayerId4.hostIds s.host) owe (IpLayerId4.hostIds h')

/-- What `v4.refused` leaves of the host when the memory refused by `no` the octets of the error about `p`: `h'`. -/
structure V4RefusedLost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (t : Nat) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (why : Refused)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (no : Storage.Refusal)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (left : Whole.State) (drops : List StackBoundary.Frame) : Prop where
  run : v4.refused mem s.host s.host.now cast false p why = ok h'
  lost : ∃ len ≤ longestError (wire p.val), IpLayerTop.MessageLost mem (hostOf c e4 e6 g4 g6) s.host q s.host.now t false len h' no ring left drops

/-- Unconditional IPv4 transport refusal refinement (`v4.refused`): refines
`Whole.Step.handBack4` (`HandBack4` with `Icmp4ErrorResponse`), preserving
`IpInv` and leaving `host.limit` / `q.errors6` completely untouched, or the memory refused the error. -/
theorem v4_refused_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (t : Nat) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (why : Refused) :
    (∃ h' owe left drops, V4RefusedPost mem c e4 e6 g4 g6 s q t cast p why h' owe left drops) ∨
      ∃ h' no ring left drops, V4RefusedLost mem c e4 e6 g4 g6 s q t cast p why h' no ring left drops := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hnone {left : Whole.State} {drops : List StackBoundary.Frame}
      (prefix_run : Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (drops.map (Whole.Ev.outTooBig t)) left)
      (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
      (run : v4.refused mem s.host s.host.now cast false p why = ok h')
      (inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } left)
      (limit_last : h'.limit.last = s.host.limit.last)
      (clock : h'.now = s.host.now)
      (ids : IpLayerId4.IdsOwe c left.owed (IpLayerId4.hostIds s.host) [] (IpLayerId4.hostIds h')) :
      (∃ h' owe left drops, V4RefusedPost mem c e4 e6 g4 g6 s q t cast p why h' owe left drops) ∨
        ∃ h' no ring left drops, V4RefusedLost mem c e4 e6 g4 g6 s q t cast p why h' no ring left drops := by
    refine .inl ⟨h', [], left, drops, {
      run, prefix_run, step := ⟨Or.inl rfl, rfl⟩, inv := ?_, limit_last, clock, ids }⟩
    simpa only [List.append_nil] using inv
  have silent (run : v4.refused mem s.host s.host.now cast false p why = ok s.host) :=
    hnone (left := q) (drops := []) (.nil rfl) s.host run hinv rfl rfl (.undrawn (.refl _) (List.forall_mem_nil _))
  have ran := v4_refused_runs mem s.host s.host.now cast false p why
  generalize href_step : v4.refused mem s.host s.host.now cast false p why = refused at ran
  cases ran with
  | unread | icmp => exact silent href_step
  | @reported h dslice htaken hp1 hdslice_w hdslice_len =>
    obtain ⟨hwf, hclean, _, _, hhl, htl, _, _, _, _, hfo, _, hpr, hsrc, hdst⟩ := htaken
    have hp1v : v4Protocol (wire p.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; unfold v4.ICMP; rfl))
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
        hinv.groups4Len hinv.groups4Take hinv.none_taken4 (by rw [hinv.cfgEq]) h.source h.destination cast)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hwf.1 h.source h.destination hsrc hdst cast
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, _, _⟩ := haddr_iff
    obtain ⟨first, hfirst⟩ : ∃ first, Host.next_hop4_for mem s.host h.destination h.source 0#u8 = ok first :=
      (ok_of_spec (next_hop4_for_spec mem s.host s4 hs4 hs4le hinv.routes4Empty
        (by rw [hinv.cfgEq, hs4eq]; exact hinv.redirect_routed) h.destination h.source 0#u8 (hinv.own_source4 _))).imp fun _ found => found.1
    have counted {left : Whole.State} {settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
        {limit : icmp.Limit} (inv : IpInv mem c e4 e6 g4 g6 { s with host := settled } left)
        (bounded : limit.tokens.val ≤ 10) :
        IpInv mem c e4 e6 g4 g6 { s with host := { settled with limit4 := limit } } left :=
      IpInvFrame.inv_frame inv [.limit4] []
          (by ip_frame_same)
          (by ip_frame_same)
          (by
            ip_frame_rest
            case limit4 => exact bounded)
    have hmtu := hostOf_mtu4_ge_576 hinv.cfgOk
    have routed := IpLayerTop.RoutedInv.of_ipInv hinv
    have answer := v4_report_runs (own := false) (now := s.host.now) (d := dslice) (.V4DestinationUnreachable (unreachableCode why)
        .Unused)
      hac (by rw [hinv.cfgEq]; omega) (fun icmp => absurd icmp hp1) hfirst hinv.limit4
      (t := t) (routed.path_room4 h.source) fun len short => routed.asks_answer (by rw [callNow_val]; exact Nat.min_le_left _ _)
        t (short.trans (by rw [hinv.cfgEq, ← hinv.icmpRoom.longest (hinv.ringFrozen ▸ hinv.ringPos)]; exact routed.mtu_le_longest))
    rw [← href_step] at answer
    generalize hran : v4.refused mem s.host s.host.now cast false p why = result at answer
    cases answer with
    | silent => exact silent hran
    | @blocked ring left drops len _ short room =>
      cases room with
      | full prefix_ _ => exact hnone prefix_.runs _ hran (prefix_.ip_inv hinv) rfl rfl (.undrawn (.refl _) (List.forall_mem_nil _))
      | @lost h' no ring left drops lost =>
        refine .inr ⟨h', no, ring, left, drops, by rw [hran, lost.same], len, ?_, lost⟩
        have := hwf.fields.total_le_len
        rw [← htl, ← hdslice_len, wire_length] at this
        rw [longestError, ite_eq_left hwf.2.1, wire_length]
        omega
    | held _ _ bounded room _ =>
      have kept := counted (room.ip_inv hinv) bounded
      obtain _ | _ | ⟨prefix_⟩ := room
      exact hnone prefix_.runs _ hran kept rfl rfl (.undrawn (.refl _) (List.forall_mem_nil _))
    | @sent ring left drops limit _ s1 _ _ leaves way bounded room _ _ cutSent quoted path fits within =>
      let host1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with icmp := ring, limit4 := limit }
      have hinv1 : IpInv mem c e4 e6 g4 g6 { s with host := host1 } left := counted (room.ip_inv hinv) bounded
      obtain _ | _ | ⟨prefix_, free, _, hasRoom⟩ := room
      have hac_ours : ac = .Ours := Library.ok_inj (hac.symm.trans leaves.ours)
      obtain ⟨haddr, hloc_d, _⟩ := hours.mp hac_ours
      have hcast_nb : cast ≠ .Broadcast := by rw [leaves.link]; exact fun e => by cases e
      have hsnz : h.source.val / 2 ^ 24 ≠ 0 := leaves.source_not_zero
      have hs28_n15 : h.source.val / 2 ^ 28 ≠ 15 := leaves.source_not_class_e
      have hfo_w : v4FragmentOffset (wire p.val) = 0 := by rw [← hfo, leaves.first_fragment]; rfl
      rw [hinv.cfgEq] at cutSent quoted within
      have hs1_short := quoted.short
      obtain rfl := cutSent.resolve_right fun part => absurd part.1 (by omega)
      have hdg := datagram4_header_eq (wire p.val) hwf
      have hd_len := hdg.length_eq
      have hwf_d := hdg.well_formed
      have hcl_d := hdg.clean
      have hhl_d := hdg.header_len
      have htl_d := hdg.total_len
      have hpr_d := hdg.protocol
      have hfo_d := hdg.fragment_offset
      have hsrc_d := hdg.src
      have hdst_d := hdg.dst
      have hsrc4_d := hdg.source_bytes
      have hdst4_d := hdg.destination_bytes
      have htrust_d : V4HeaderTrusted (datagram4 (wire p.val)) :=
        V4HeaderTrustedFields.spec
          { len_ge_20 := hwf_d.fields.len_ge_20, version_4 := hwf_d.fields.version_4,
            ihl_ge_5 := hwf_d.fields.ihl_ge_5,
            len_ge_header := (by
              have := hwf_d.fields.header_le_total; have := hwf_d.fields.total_le_len
              unfold v4HeaderLen; omega),
            checksum_ok := hwf_d.fields.checksum_ok }
      have hquote : Icmp4Quote (datagram4 (wire p.val)) (wire s1.val) := hdslice_w ▸ quoted.quote
      obtain ⟨h', hsend⟩ :=
        v4_send_spec mem c e4 e6 g4 g6 { s with host := host1 } left hinv1 free h.destination h.source
          (.V4DestinationUnreachable (unreachableCode why) .Unused) s1 hasRoom
          (.destinationUnreachable (unreachableCode why).bv none (wire s1.val))
          ⟨by cases why <;> [exact Or.inl rfl; exact Or.inr rfl], rfl⟩ (IpLayerTop.quote_header hquote htrust_d)
          path fits within
      have hlim' : h'.limit.last = s.host.limit.last := by rw [hsend.kept]
      have hnow' : h'.now = s.host.now := by rw [hsend.kept]
      have href_final : v4.refused mem s.host s.host.now cast false p why = ok h' :=
        hran.trans ((way.sends ring limit _ s1).trans hsend.run)
      rcases hsend.outcome with ⟨_, ids, hinv'⟩ | ⟨nh, f, out, _, hq, ids, hinv'⟩
      · exact hnone prefix_.runs h' href_final hinv' hlim' hnow' ids
      · have hcar := hq.carries.carries (by omega)
        have hwhole_o := hq.unfragmented
        have httl_o := hq.ttl_eq
        have hpr_o := hq.protocol_icmp
        have hsrc_o := hq.src_eq
        have hdst_o := hq.dst_eq
        have hx_o := hq.payload_encodes
        have hf_len_s := hq.length_eq
        have h20w : 20 ≤ (wire p.val).length := hwf.1
        have hdst_nb : destination4 (wire p.val) = natBytes 4 h.destination.val := by
          have h4 : (destination4 (wire p.val)).length = 4 := by
            unfold destination4 slice; simp only [List.length_take, List.length_drop]; omega
          rw [← natBytes_addr4 (destination4 (wire p.val)) h4]
          apply congrArg (natBytes 4)
          simp only [addr4, BitVec.toNat_ofNat]
          have hbe : beNat (destination4 (wire p.val)) 0 4 = h.destination.val := by
            rw [hdst]; unfold destination4 v4Dst be32
            simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            simp [List.getElem?_take, List.getElem?_drop]
          rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
        have hsrc_nb : source4 (wire p.val) = natBytes 4 h.source.val := by
          have h4 : (source4 (wire p.val)).length = 4 := by
            unfold source4 slice; simp only [List.length_take, List.length_drop]; omega
          rw [← natBytes_addr4 (source4 (wire p.val)) h4]
          apply congrArg (natBytes 4)
          simp only [addr4, BitVec.toNat_ofNat]
          have hbe : beNat (source4 (wire p.val)) 0 4 = h.source.val := by
            rw [hsrc]; unfold source4 v4Src be32
            simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            simp [List.getElem?_take, List.getElem?_drop]
          rw [hbe, Nat.mod_eq_of_lt (u32_lt h.source)]
        have haddr_d : Addressed4 (hostOf c e4 e6 g4 g6) (datagram4 (wire p.val)) (castOf cast) := by
          unfold Addressed4 at haddr ⊢; rw [hsrc4_d, hdst4_d]; exact haddr
        obtain ⟨d_orig, hdm_d, hacc_d⟩ := hostDelivery4_accept (hostOf c e4 e6 g4 g6) (datagram4 (wire p.val))
          (castOf cast) hwf_d haddr_d (hcl_d hclean)
        simp only [Ipv4HostDelivery, ↓reduceIte] at hacc_d
        have hfo_orig : d_orig.header.fragmentOffset = 0 := by
          unfold ipv4Meaning at hdm_d; dsimp only at hdm_d
          split at hdm_d
          · split at hdm_d
            · cases hdm_d; exact BitVec.eq_of_toNat_eq (by simp [hfo_d, hfo_w])
            · cases hdm_d
          · cases hdm_d
        obtain ⟨hnb_d, hlt14_d, hne0_d, hne127_d⟩ := local4_facts c e4 e6 g4 g6 hinv.cfgOk h.destination hloc_d
        have hvs := Addressed4.valid_source haddr
        rw [hsrc_nb, validSource4_hostOf_iff] at hvs
        have hdst_b_f : broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val)) = false :=
          Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, broadcastTo4_hostOf_iff]; exact hnb_d)
        have hnsupp : ¬ Icmp4ErrorSuppressed false
            (errorContext4 (hostOf c e4 e6 g4 g6) (hostOf c e4 e6 g4 g6).upper4).srcIsBroadcast
            ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val))⟩ := by
          unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden Ipv4Arrival.linkLayerBroadcast
          simp only [Bool.false_eq_true, false_and, or_false, hdst_b_f, hpr_d, hfo_d, hfo_w, hsrc_d, hdst_d]
          have hdst_bv : (BitVec.ofNat 32 (v4Dst (wire p.val))).toNat = h.destination.val := by
            rw [BitVec.toNat_ofNat, ← hdst, Nat.mod_eq_of_lt (u32_lt h.destination)]
          have hsrc_bv : (BitVec.ofNat 32 (v4Src (wire p.val))).toNat = h.source.val := by
            rw [BitVec.toNat_ofNat, ← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)]
          rintro (⟨h1, _, _⟩ | hbc | hmc | hlim | h0d | hlb | hfnz | h0s | h127s | hdir_s | hlims | hmcs | hces)
          · exact hp1v h1
          · cases hbc
          · unfold v4IsMulticast at hmc; rw [hdst_bv] at hmc; omega
          · unfold v4IsLimitedBroadcast at hlim; rw [hdst_bv] at hlim
            exact hnb_d (Or.inl hlim)
          · unfold v4IsThisNetwork at h0d; rw [hdst_bv] at h0d; omega
          · cases cast <;> simp [castOf] at hlb hcast_nb
          · exact hfnz rfl
          · unfold v4IsThisNetwork at h0s; rw [hsrc_bv] at h0s; omega
          · unfold v4IsLoopback at h127s; rw [hsrc_bv] at h127s; exact hvs (Or.inr (Or.inl h127s))
          · unfold errorContext4 at hdir_s; dsimp only at hdir_s
            rw [hsrc_bv, Bool.or_eq_true, broadcast4_hostOf_iff, linkLocalBroadcast4_natBytes] at hdir_s
            exact hdir_s.elim (hvs <| .inr <| .inr ·) (hvs <| .inl <| .inr <| .inr ·)
          · unfold v4IsLimitedBroadcast at hlims; rw [hsrc_bv] at hlims
            exact hvs (Or.inl (Or.inr (Or.inl hlims)))
          · unfold v4IsMulticast at hmcs; rw [hsrc_bv] at hmcs; exact hvs (Or.inl (Or.inl (by omega)))
          · unfold v4IsClassE at hces; rw [hsrc_bv] at hces
            exact hs28_n15 hces.1
        have hown_src : (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress out.header.src := by
          rw [hsrc_o]
          show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 h.destination.val) = true
          rw [local4_hostOf_iff]; exact hloc_d
        have hndir_dst : ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast (BitVec.ofNat 32 (v4Dst (datagram4 (wire p.val)))) := by
          rw [hdst_d]
          show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 (BitVec.ofNat 32 (v4Dst (wire p.val))).toNat) = true
          rw [BitVec.toNat_ofNat, ← hdst, Nat.mod_eq_of_lt (u32_lt h.destination), broadcast4_hostOf_iff]
          intro h1; exact hnb_d (Or.inr (Or.inr h1))
        have hmay_send : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out := by
          refine Ipv4HostMaySendFields.spec
              { ttl_ne := (by rw [httl_o]; have := hinv.cfgOk.hop_limit_pos; omega),
                source_ok := Or.inl ⟨hown_src,
              by unfold v4IsThisNetwork; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 0; omega,
              by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_d (Or.inl (by simpa using e)),
              by rw [hsrc_o]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h.destination.val) = true
                 rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1)),
              by unfold v4IsMulticast; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 28 = 14; omega⟩,
                dest_not_this_network := (by unfold v4IsThisNetwork; rw [hdst_o]; change ¬ h.source.val / 2 ^ 24 = 0; omega),
                loopback_off_network := (fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 127; omega,
              by unfold v4IsLoopback; rw [hdst_o]; change ¬ h.source.val / 2 ^ 24 = 127
                 intro h1; exact hvs (Or.inr (Or.inl h1))⟩),
                link_broadcast_ok := (fun h => by cases h) }
        have hdst_out : out.header.dst = BitVec.ofNat 32 (v4Src (datagram4 (wire p.val))) := by
          rw [hdst_o, hsrc_d]; exact BitVec.eq_of_toNat_eq (by
            simp [← hsrc])
        cases why with
        | Protocol =>
          have herr_for : Icmp4ErrorFor
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noTransport ≠ .noTransport)))
              (datagram4 (wire p.val)) .protocolUnreachable (.destinationUnreachable (unreachableCode .Protocol).bv none (wire s1.val)) :=
            ⟨⟨d_orig, hdm_d, hacc_d, hfo_orig⟩, by rw [hpr_d]; exact hp1v,
              by simp [errorContext4, hpr_d], wire s1.val, rfl⟩
          have herr_resp : Icmp4ErrorResponse
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noTransport ≠ .noTransport)))
              ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val))⟩
              .protocolUnreachable out (.destinationUnreachable (unreachableCode .Protocol).bv none (wire s1.val)) :=
            ⟨Or.inl htrust_d, (fun h _ => by cases h), hnsupp, hndir_dst, hown_src, hmay_send,
              hwhole_o, ⟨f.bytes, hcar.1⟩, hpr_o, hdst_out, hx_o, herr_for, hquote⟩
          exact .inl ⟨h', [f], left, drops, {
            run := href_final,
            prefix_run := prefix_.runs,
            step := ⟨Or.inr ⟨out, out, _, .inl rfl, Or.inl ⟨f, rfl, hcar, by
              rw [sendLimit_hostOf c e4 e6 g4 g6 left.paths]
              simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
              omega⟩, herr_resp⟩, rfl⟩,
            inv := hinv',
            limit_last := hlim',
            clock := hnow',
            ids }⟩
        | Port =>
          have herr_for : Icmp4ErrorFor
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noPort ≠ .noTransport)))
              (datagram4 (wire p.val)) .portUnreachable (.destinationUnreachable (unreachableCode .Port).bv none (wire s1.val)) :=
            ⟨⟨d_orig, hdm_d, hacc_d, hfo_orig⟩, by simp [errorContext4], wire s1.val, rfl⟩
          have herr_resp : Icmp4ErrorResponse
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noPort ≠ .noTransport)))
              ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val))⟩
              .portUnreachable out (.destinationUnreachable (unreachableCode .Port).bv none (wire s1.val)) :=
            ⟨Or.inl htrust_d, (fun h _ => by cases h), hnsupp, hndir_dst, hown_src, hmay_send,
              hwhole_o, ⟨f.bytes, hcar.1⟩, hpr_o, hdst_out, hx_o, herr_for, hquote⟩
          exact .inl ⟨h', [f], left, drops, {
            run := href_final,
            prefix_run := prefix_.runs,
            step := ⟨Or.inr ⟨out, out, _, .inl rfl, Or.inl ⟨f, rfl, hcar, by
              rw [sendLimit_hostOf c e4 e6 g4 g6 left.paths]
              simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
              omega⟩, herr_resp⟩, rfl⟩,
            inv := hinv',
            limit_last := hlim',
            clock := hnow',
            ids }⟩

/-- `v4_refused_spec`, the error owed or lost. -/
theorem v4_given_back {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (inv : IpInv mem c e4 e6 g4 g6 s q) (t : Nat) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused) :
    ∃ h' es q', v4.refused mem s.host s.host.now cast false p why = ok h' ∧
      IpLayerTop.GivenBack mem c e4 e6 g4 g6 s q t (wire p.val) (castOf cast) (IpLayerTop.handBackOf why) h' es q' := by
  obtain ⟨h', owe, left, drops, post⟩ | ⟨h', no, ring, left, drops, run, len, short, lost⟩ :=
    v4_refused_spec mem c e4 e6 g4 g6 s q inv t cast p why
  · refine ⟨h', _, _, post.run, {
      events := ⟨drops, _, rfl, .four owe⟩, inv := post.inv, clock := post.clock
      ids := fun i idle => ?_, reasm := ?_ }⟩
    · cases why <;> exact (IpLayerId4.IdsRun.queue_drops post.prefix_run).snoc (.inl post.step) (post.ids.after idle)
    · change left.reasm = q.reasm
      rw [(outTooBig_runs post.prefix_run drops rfl).2]
  · exact ⟨h', _, _, run, lost.given_back (by simpa [wire_length] using short) inv _ _⟩

end IpLayerV4
