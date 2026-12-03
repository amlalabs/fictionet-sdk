import IpLayerV4Deliver

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

open scoped Classical

/-! ## `v4.refused` refinement (100% unconditional, zero `Refused4Ok`) -/

theorem datagram4_header_eq (w : List UInt8) (hw : WellFormed4 w) :
    (datagram4 w).length = v4TotalLength w ∧
    WellFormed4 (datagram4 w) ∧
    (Clean4 w → Clean4 (datagram4 w)) ∧
    v4HeaderLen (datagram4 w) = v4HeaderLen w ∧
    v4TotalLength (datagram4 w) = v4TotalLength w ∧
    v4Protocol (datagram4 w) = v4Protocol w ∧
    v4FragmentOffset (datagram4 w) = v4FragmentOffset w ∧
    v4Src (datagram4 w) = v4Src w ∧
    v4Dst (datagram4 w) = v4Dst w ∧
    source4 (datagram4 w) = source4 w ∧
    destination4 (datagram4 w) = destination4 w := by
  have htl_le : v4TotalLength w ≤ w.length := hw.2.2.2.2.1
  have hhl_le : v4HeaderLen w ≤ v4TotalLength w := hw.2.2.2.1
  have h20 : 20 ≤ v4TotalLength w := by have := hw.2.2.1; unfold v4HeaderLen at hhl_le; omega
  have hlen_d : (datagram4 w).length = v4TotalLength w := by unfold datagram4; simp [htl_le]
  have hba : ∀ i < 20, byteAt (datagram4 w) i = byteAt w i := fun i hi => by
    unfold datagram4 byteAt; simp [List.getElem?_take, show i < v4TotalLength w by omega]
  have hihl : v4Ihl (datagram4 w) = v4Ihl w := by unfold v4Ihl; rw [hba 0 (by omega)]
  have hhl : v4HeaderLen (datagram4 w) = v4HeaderLen w := by unfold v4HeaderLen; rw [hihl]
  have htl : v4TotalLength (datagram4 w) = v4TotalLength w := by
    unfold v4TotalLength be16 beNat
    simp [List.range_succ, hba 2 (by omega), hba 3 (by omega)]
  have hpr : v4Protocol (datagram4 w) = v4Protocol w := by unfold v4Protocol; rw [hba 9 (by omega)]
  have hfo : v4FragmentOffset (datagram4 w) = v4FragmentOffset w := by
    unfold v4FragmentOffset be16 beNat
    simp [List.range_succ, hba 6 (by omega), hba 7 (by omega)]
  have hsrc : v4Src (datagram4 w) = v4Src w := by
    unfold v4Src be32 beNat
    simp [List.range_succ, hba 12 (by omega), hba 13 (by omega), hba 14 (by omega), hba 15 (by omega)]
  have hdst : v4Dst (datagram4 w) = v4Dst w := by
    unfold v4Dst be32 beNat
    simp [List.range_succ, hba 16 (by omega), hba 17 (by omega), hba 18 (by omega), hba 19 (by omega)]
  have hhdr : header4 (datagram4 w) = header4 w := by
    unfold header4; rw [hihl]; unfold datagram4; unfold v4HeaderLen at hhl_le
    rw [List.take_take, Nat.min_eq_left hhl_le]
  have hsrc4 : source4 (datagram4 w) = source4 w := by
    unfold source4 datagram4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hdst4 : destination4 (datagram4 w) = destination4 w := by
    unfold destination4 datagram4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hwf_d : WellFormed4 (datagram4 w) :=
    ⟨by rw [hlen_d]; exact h20, by rw [hba 0 (by omega)]; exact hw.2.1,
     by rw [hihl]; exact hw.2.2.1, by rw [hihl, htl]; exact hw.2.2.2.1,
     by rw [htl, hlen_d], by rw [hhdr]; exact hw.2.2.2.2.2⟩
  have hcl_d : Clean4 w → Clean4 (datagram4 w) := by
    intro hc; unfold Clean4 optionsFault4 routeOpen4 at hc ⊢; rw [hhdr]; exact hc
  exact ⟨hlen_d, hwf_d, hcl_d, hhl, htl, hpr, hfo, hsrc, hdst, hsrc4, hdst4⟩

private def mayReport4Bool (a : v4.Cast4) (l : fictionet_interface_packets.LinkCast) (u : U32) : Bool :=
  (match a with | .Ours => true | _ => false) &&
  (match l with | .Broadcast => false | _ => true) &&
  (u != 0#u32)

theorem mayReport4Bool_elim (a : v4.Cast4) (l : fictionet_interface_packets.LinkCast) (u : U32)
    (h : mayReport4Bool a l u = true) : a = .Ours ∧ l ≠ .Broadcast ∧ u ≠ 0#u32 := by
  unfold mayReport4Bool at h
  cases a <;> cases l <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, bne_iff_ne] at h
  all_goals first | cases h | exact ⟨rfl, (fun e => by cases e), h⟩

/-- Unconditional IPv4 transport refusal refinement (`v4.refused`): refines
`Whole.Step.handBack4` (`HandBack4` with `Icmp4ErrorResponse`), preserving
`IpInv` and leaving `host.limit` / `q.errors6` completely untouched. -/
theorem v4_refused_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (now : U64) (t : Nat) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (why : Refused) :
    ∃ h' owe, v4.refused mem s.host now cast p why = ok h' ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.handBack4 t (wire p.val) (castOf cast)
          (match why with | .Protocol => .noTransport | .Port => .noPort) owe)
        { q with owed := q.owed ++ owe } ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } ∧
      h'.limit.last = s.host.limit.last ∧ h'.now = s.host.now := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  let hb : Whole.HandBack := match why with | .Protocol => .noTransport | .Port => .noPort
  have hnone : ∀ (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      v4.refused mem s.host now cast p why = ok h' →
      IpInv mem c e4 e6 g4 g6 { s with host := h' } q →
      h'.limit.last = s.host.limit.last → h'.now = s.host.now →
      ∃ h'' owe, v4.refused mem s.host now cast p why = ok h'' ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.handBack4 t (wire p.val) (castOf cast) hb owe)
          { q with owed := q.owed ++ owe } ∧
        IpInv mem c e4 e6 g4 g6 { s with host := h'' } { q with owed := q.owed ++ owe } ∧
        h''.limit.last = s.host.limit.last ∧ h''.now = s.host.now := by
    intro h' heq hinv' hlim' hnow'
    refine ⟨h', [], heq, ⟨Or.inl rfl, rfl⟩, ?_, hlim', hnow'⟩
    have : { q with owed := q.owed ++ [] } = q := by cases q; simp
    rw [this]; exact hinv'
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec p)
  cases ot with
  | none =>
    exact hnone s.host (by unfold v4.refused; rw [hot, bind_ok]) hinv rfl rfl
  | some h =>
    obtain ⟨hwf, hclean, _, _, hhl, htl, _, _, _, _, hfo, _, hpr, hsrc, hdst⟩ := htaken
    by_cases hp1 : h.protocol = 1#u8
    · exact hnone s.host (by unfold v4.refused; rw [hot, bind_ok]; simp [hicmp_n, hp1]) hinv rfl rfl
    have hp1v : v4Protocol (wire p.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; rfl))
    obtain ⟨dslice, hdslice, hdslice_eq, hdslice_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
          { «end» := h.total_len } ⦃ sl =>
          sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl⟩
      exact ⟨hsl, by simp [Slice.length, hsl, List.slice, show h.total_len.val ≤ p.val.length from by
        have := hwf.2.2.2.2.1; rw [hlen] at this; rw [htl]; simpa [Slice.length] using this]⟩)
    have hdslice_w : wire dslice.val = datagram4 (wire p.val) := by
      rw [hdslice_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
    let codeU : U8 := match why with | .Protocol => 2#u8 | .Port => 3#u8
    have href_step : v4.refused mem s.host now cast p why =
        v4.report mem s.host now cast h dslice (.V4DestinationUnreachable codeU .Unused) := by
      unfold v4.refused
      rw [hot, bind_ok]; dsimp only
      simp only [hicmp_n, hp1, ↓reduceIte, bind_ok, hdslice]
      cases why <;> simp [codeU, bind_ok]
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
        hinv.groups4.1 hinv.groups4.2 (by rw [hinv.cfgEq]; exact hinv.defaults.1) h.source h.destination cast)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hwf.1 h.source h.destination hsrc hdst cast
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, _, _⟩ := haddr_iff
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have hmay_eval : v4.may_report4 h.source ac cast = ok (mayReport4Bool ac cast s24) := by
      unfold v4.may_report4 mayReport4Bool
      cases ac <;> cases cast <;> simp [hs24, bind_ok]
    by_cases hmay : mayReport4Bool ac cast s24 = false
    · exact hnone s.host (by rw [href_step]; unfold v4.report; rw [hac, bind_ok, hmay_eval, bind_ok, hmay]; rfl) hinv rfl rfl
    have hmay_t : mayReport4Bool ac cast s24 = true := Bool.eq_true_of_not_eq_false hmay
    obtain ⟨hac_ours, hcast_nb, hs24_nz⟩ := mayReport4Bool_elim ac cast s24 hmay_t
    have hsnz : h.source.val / 2 ^ 24 ≠ 0 := fun e => hs24_nz (UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl))
    obtain ⟨haddr, hloc_d, _⟩ := hours.mp hac_ours
    by_cases hfo_nz : h.fragment_offset != 0#u16
    · exact hnone s.host (by rw [href_step]; unfold v4.report; rw [hac, bind_ok, hmay_eval, bind_ok, hmay_t]; simp only [bind_ok, ↓reduceIte, hfo_nz]) hinv rfl rfl
    have hfo0 : h.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (by simpa using hfo_nz)
    have hfo_w : v4FragmentOffset (wire p.val) = 0 := by rw [← hfo, hfo0]; rfl
    -- Run `icmp.Limit.take s.host.limit4 now` (leaves `s.host.limit` and `q.errors6` untouched!):
    obtain ⟨allowed, lim4', hlim4_ok, htok4'⟩ := limit_take_ok s.host.limit4 now hinv.limit4
    let host1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { s.host with limit4 := lim4' }
    have hinv1 : IpInv mem c e4 e6 g4 g6 { s with host := host1 } q :=
      { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
        pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
        groups4 := hinv.groups4, groups6 := hinv.groups6,
        last4 := hinv.last4, last4Redir := hinv.last4Redir,
        last6 := hinv.last6, reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
        owed := hinv.owed, icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize,
        owedOk := hinv.owedOk, limit := hinv.limit, limit4 := htok4',
        limitNow := hinv.limitNow, paths := hinv.paths,
        sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone, defaults := hinv.defaults, frozen := hinv.frozen_of rfl rfl rfl rfl rfl, sound := hinv.sound, v4Live := hinv.v4Live, pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
    have hrep_lim : v4.report mem s.host now cast h dslice (.V4DestinationUnreachable codeU .Unused) =
        if allowed then do
          let i1 ← h.header_len + 8#usize
          let quoted ← if Slice.len dslice < i1 then ok (Slice.len dslice) else ok i1
          let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) dslice { «end» := quoted }
          v4.send mem host1 (h.destination, h.source) (.V4DestinationUnreachable codeU .Unused) s1
        else ok host1 := by
      unfold v4.report
      rw [hac, bind_ok, hmay_eval, bind_ok, hmay_t]
      simp only [bind_ok, ↓reduceIte, hfo_nz, hicmp_n, hp1, hlim4_ok]
      rfl
    cases allowed with
    | false =>
      exact hnone host1 (by rw [href_step, hrep_lim]; rfl) hinv1 rfl rfl
    | true =>
      have hhl60 : h.header_len.val ≤ 60 := by
        rw [hhl]; unfold v4HeaderLen
        have : v4Ihl (wire p.val) < 16 := by unfold v4Ihl; omega
        omega
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (show h.header_len + 8#usize ⦃ x => x.val = h.header_len.val + 8 ⦄ by
        step as ⟨x, hx⟩; exact hx)
      let qlen : Usize := if Slice.len dslice < i1 then Slice.len dslice else i1
      have hqlen_eq : (if Slice.len dslice < i1 then ok (Slice.len dslice) else ok i1) = ok qlen := by
        dsimp only [qlen]; split_ifs <;> rfl
      have hqlen_val : qlen.val = min dslice.length (h.header_len.val + 8) := by
        dsimp only [qlen]; split_ifs with hlt
        · have h1 : dslice.length < i1.val := hlt
          have h2 : (Slice.len dslice).val = dslice.length := rfl
          rw [hi1v] at h1; rw [h2]; omega
        · have h1 : ¬ dslice.length < i1.val := hlt
          rw [hi1v] at h1 ⊢; omega
      have hqlen_le : qlen.val ≤ dslice.length := by rw [hqlen_val]; exact Nat.min_le_left _ _
      obtain ⟨s1, hs1, hs1_eq, hs1_len⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) dslice
            { «end» := qlen } ⦃ sl =>
            sl.val = dslice.val.slice 0 qlen.val ∧ sl.length = qlen.val ⦄ by
        step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
      have hs1_le68 : s1.length ≤ 68 := by rw [hs1_len, hqlen_val]; omega
      have hs1_qok : (wire s1.val).length ≥ 20 ∧ v4Version (wire s1.val) = 4 ∧
          v4Ihl (wire s1.val) ≥ 5 ∧ (wire s1.val).length ≥ v4HeaderLen (wire s1.val) := by
        have hs1_take : wire s1.val = (datagram4 (wire p.val)).take qlen.val := by
          rw [hs1_eq, ← hdslice_w]; simp [List.slice, wire_take]
        have hhl_le_q : v4HeaderLen (wire p.val) ≤ qlen.val := by
          have h1 : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.2.2.2.1
          rw [hqlen_val, hdslice_len, hhl, htl]; exact Nat.le_min.mpr ⟨h1, by omega⟩
        have hlen_s1 : (wire s1.val).length = qlen.val := by rw [wire_length, show s1.val.length = s1.length from rfl, hs1_len]
        have h20_q : 20 ≤ qlen.val := by have := hwf.2.2.1; unfold v4HeaderLen at hhl_le_q; omega
        have hb0 : byteAt (wire s1.val) 0 = byteAt (wire p.val) 0 := by
          rw [hs1_take]; unfold datagram4 byteAt
          have htl_pos : 0 < v4TotalLength (wire p.val) := by have := hwf.2.2.1; have := hwf.2.2.2.1; unfold v4HeaderLen at *; omega
          simp [List.getElem?_take, show 0 < qlen.val by omega, htl_pos]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · unfold v4Version; rw [hb0]; exact hwf.2.1
        · unfold v4Ihl; rw [hb0]; exact hwf.2.2.1
        · unfold v4HeaderLen v4Ihl; rw [hb0, hlen_s1]; exact hhl_le_q
      obtain ⟨h', hv4s, _, _, _, _, _, _, _, hlim', _, hnow', _, _, _, _, _, _, _, _, _, _, _, _, hsend_res⟩ :=
        v4_send_spec mem c e4 e6 g4 g6 { s with host := host1 } q hinv1 h.destination h.source
          (.V4DestinationUnreachable codeU .Unused) s1
          (.destinationUnreachable codeU.bv none (wire s1.val))
          ⟨by cases why <;> [exact Or.inl rfl; exact Or.inr rfl], rfl⟩ hs1_qok (by
            have h96 : (96 : Nat) ≤ Usize.max := by clear * -; scalar_tac
            omega)
      have hv4s' : v4.send mem host1 (h.destination, h.source) (.V4DestinationUnreachable codeU .Unused) s1 = ok h' := hv4s
      have href_final : v4.refused mem s.host now cast p why = ok h' := by
        rw [href_step, hrep_lim]
        simp only [↓reduceIte, hi1, bind_ok, hqlen_eq, hs1, hv4s']
      rcases hsend_res with ⟨_, hinv'⟩ |
        ⟨nh, f, out, hle_mtu_s, _, _, hcar, hwhole_o, _, _, _, _, _, _, _, httl_o, hpr_o, hsrc_o, hdst_o, _, hx_o,
         _, hf_len_s, _, howed_f, hinv'⟩
      · exact hnone h' href_final hinv' (congrArg icmp.Limit.last hlim') hnow'
      · -- Frame `f` queued! Prove `HandBack4` (`Icmp4ErrorResponse`)!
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
        obtain ⟨hd_len, hwf_d, hcl_d, hhl_d, htl_d, hpr_d, hfo_d, hsrc_d, hdst_d, hsrc4_d, hdst4_d⟩ :=
          datagram4_header_eq (wire p.val) hwf
        have htrust_d : V4HeaderTrusted (datagram4 (wire p.val)) :=
          ⟨hwf_d.1, hwf_d.2.1, hwf_d.2.2.1, by have := hwf_d.2.2.2.1; have := hwf_d.2.2.2.2.1; unfold v4HeaderLen; omega,
           hwf_d.2.2.2.2.2⟩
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
        have hvs := haddr.2.1
        rw [hsrc_nb, validSource4_hostOf_iff] at hvs
        have hdst_b_f : broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val)) = false :=
          Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, broadcastTo4_hostOf_iff]; exact hnb_d)
        have hnsupp : ¬ Icmp4ErrorSuppressed false
            (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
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
          · rw [hsrc_bv, broadcast4_hostOf_iff] at hdir_s; exact hvs (Or.inr (Or.inr hdir_s))
          · unfold v4IsLimitedBroadcast at hlims; rw [hsrc_bv] at hlims
            exact hvs (Or.inl (by omega))
          · unfold v4IsMulticast at hmcs; rw [hsrc_bv] at hmcs; exact hvs (Or.inl (by omega))
          · unfold v4IsClassE at hces; rw [hsrc_bv] at hces; exact hvs (Or.inl (by omega))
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
          refine ⟨by rw [httl_o]; have := hinv.cfgOk.2.2.1; omega,
            Or.inl ⟨hown_src,
              by unfold v4IsThisNetwork; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 0; omega,
              by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_d (Or.inl (by simpa using e)),
              by rw [hsrc_o]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h.destination.val) = true
                 rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1)),
              by unfold v4IsMulticast; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 28 = 14; omega⟩,
            by unfold v4IsThisNetwork; rw [hdst_o]; change ¬ h.source.val / 2 ^ 24 = 0; omega,
            fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 127; omega,
              by unfold v4IsLoopback; rw [hdst_o]; change ¬ h.source.val / 2 ^ 24 = 127
                 intro h1; exact hvs (Or.inr (Or.inl h1))⟩,
            fun h => by cases h⟩
        have hdst_out : out.header.dst = BitVec.ofNat 32 (v4Src (datagram4 (wire p.val))) := by
          rw [hdst_o, hsrc_d]; exact BitVec.eq_of_toNat_eq (by
            simp [← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)])
        have hquote : Icmp4Quote (datagram4 (wire p.val)) (wire s1.val) := by
          have hs1_take : wire s1.val = (datagram4 (wire p.val)).take qlen.val := by
            rw [hs1_eq, ← hdslice_w]; simp [List.slice, wire_take]
          refine ⟨by rw [hs1_take]; exact List.take_prefix _ _, ?_⟩
          rw [wire_length, show s1.val.length = s1.length from rfl, hs1_len, hqlen_val,
            hd_len, hhl_d, hhl, hdslice_len, htl]
        cases why with
        | Protocol =>
          have herr_for : Icmp4ErrorFor
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noTransport ≠ .noTransport)))
              (datagram4 (wire p.val)) .protocolUnreachable (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨⟨d_orig, hdm_d, hacc_d, hfo_orig⟩, by rw [hpr_d]; exact hp1v,
              by simp [errorContext4, hpr_d], wire s1.val, rfl⟩
          have herr_resp : Icmp4ErrorResponse
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noTransport ≠ .noTransport)))
              ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val))⟩
              .protocolUnreachable out (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨Or.inl htrust_d, (fun h _ => by cases h), hnsupp, hndir_dst, hown_src, hmay_send,
              hwhole_o, ⟨f.bytes, hcar.1⟩, hpr_o, hdst_out, hx_o, herr_for, hquote⟩
          exact ⟨h', [f], href_final,
            ⟨Or.inr ⟨out, _, Or.inl ⟨f, rfl, hcar, by
              rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
              simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
              omega⟩, herr_resp⟩, rfl⟩,
            hinv', congrArg icmp.Limit.last hlim', hnow'⟩
        | Port =>
          have herr_for : Icmp4ErrorFor
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noPort ≠ .noTransport)))
              (datagram4 (wire p.val)) .portUnreachable (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨⟨d_orig, hdm_d, hacc_d, hfo_orig⟩, by simp [errorContext4], wire s1.val, rfl⟩
          have herr_resp : Icmp4ErrorResponse
              (errorContext4 (hostOf c e4 e6 g4 g6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noPort ≠ .noTransport)))
              ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 (wire p.val))⟩
              .portUnreachable out (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨Or.inl htrust_d, (fun h _ => by cases h), hnsupp, hndir_dst, hown_src, hmay_send,
              hwhole_o, ⟨f.bytes, hcar.1⟩, hpr_o, hdst_out, hx_o, herr_for, hquote⟩
          exact ⟨h', [f], href_final,
            ⟨Or.inr ⟨out, _, Or.inl ⟨f, rfl, hcar, by
              rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
              simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
              omega⟩, herr_resp⟩, rfl⟩,
            hinv', congrArg icmp.Limit.last hlim', hnow'⟩

/-! ## `v4.held` and `v4.timed_out` specs (for IPv4 reassembly and `Ip.expire`) -/

/-- Exact specification of `v4.held` on a whole (rejoined) IPv4 datagram `unit`:
returns `some u` with `Recv4` (non-ICMP) or `RecvIcmp4 + Answer4` (ICMP error),
or `none` when not destined for a transport. -/
theorem v4_held_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hcfg : host.config = c) (hok : ConfigOk c e4 e6 g4 g6)
    (hnoany : c.any_ip = false)
    (s4 : Slice Cidr4) (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (hg4le : host.groups4_len.val ≤ 8) (hg4eq : host.groups4.val.take host.groups4_len.val = g4)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8)
    (hwh : Whole4 (wire unit.val)) :
    ∃ ou, v4.held mem host cast unit = ok ou ∧
      match ou with
      | some u =>
          WellFormed4 (wire unit.val) ∧ Clean4 (wire unit.val) ∧
          Addressed4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) ∧
          (∀ pr' dg', u = .Upward (.Transport pr' dg') →
            wire dg'.packet.val = datagram4 (wire unit.val) ∧ dg'.link = cast) ∧
          ((v4Protocol (wire unit.val) ≠ 1 ∧
            ∃ out, Recv4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) out ∧
              (∃ pr d, out = .transport pr d ∧ ReadUp4 u (.upward (.transport pr d)))) ∨
           (v4Protocol (wire unit.val) = 1 ∧
            IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) ∧
            ∃ out, RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) out ∧
              (∃ pr e, out = .error pr e ∧ ReadUp4 u (.upward (.error pr e))) ∧
              ∀ t st, ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t st (wire unit.val) (castOf cast) act [] st))
      | none =>
          (¬ Accepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast)) ∨
          (v4Protocol (wire unit.val) = 1 ∧
            RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) .none) := by
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec unit)
  cases ot with
  | none =>
    exact ⟨none, by unfold v4.held; rw [hot, bind_ok], Or.inl (fun hacc => htaken ⟨hacc.1, hacc.2.2.2⟩)⟩
  | some h =>
    obtain ⟨hwf, hclean, _, hmean_ex, hhl, htl, _, _, _, _, _, httl, hpr, hsrc, hdst⟩ := htaken
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c e4 e6 g4 g6 hok host s4 hs4 hs4le hs4eq hg4le hg4eq
        (by rw [hcfg]; exact hnoany) h.source h.destination cast)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hok (wire unit.val) hwf.1 h.source h.destination hsrc hdst cast
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, hbc, _⟩ := haddr_iff
    by_cases hac_not : ac = .Not
    · exact ⟨none, by unfold v4.held; rw [hot, bind_ok]; dsimp only; rw [hac, bind_ok]; simp [hac_not],
        Or.inl (fun hacc => hne_not.mpr hacc.2.2.1 hac_not)⟩
    have hac_acq : ac ≠ .Acquiring := by
      rw [hac_eq]; split_ifs <;> cases cast <;> nofun
    have haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) := hne_not.mp hac_not
    have hacc : Accepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) := ⟨hwf, hwh, haddr, hclean⟩
    have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
    by_cases hp1 : h.protocol = 1#u8
    · have hp1v : v4Protocol (wire unit.val) = 1 := by rw [← hpr, hp1]; rfl
      have hlen : (wire unit.val).length = unit.length := by simp [Slice.length]
      have hhl_tl : h.header_len.val ≤ h.total_len.val := by rw [hhl, htl]; exact hwf.2.2.2.1
      have htl_le : h.total_len.val ≤ unit.length := by rw [htl, ← hlen]; exact hwf.2.2.2.2.1
      obtain ⟨msg, hmsg_op, hmsg_eq, _⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) unit
            { start := h.header_len, «end» := h.total_len } ⦃ sl =>
            sl.val = unit.val.slice h.header_len.val h.total_len.val ∧
            sl.length = h.total_len.val - h.header_len.val ⦄ by
        step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
      have hmsg_w : wire msg.val = payload4 (wire unit.val) := by
        rw [hmsg_eq, hhl, htl]; unfold payload4 slice v4HeaderLen; simp only [List.slice, wire_take, wire_drop]
      have hmsg_wlen : (payload4 (wire unit.val)).length = msg.length := by rw [← hmsg_w, wire_length]
      obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
      have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire unit.val)) := by rw [← hmsg_w]; exact hcsum_iff
      have hstep_icmp : v4.held mem host cast unit =
          (if (Slice.len msg < 8#usize) || (csum != 0#u16) then ok none
           else do
             let kind ← Slice.index_usize msg 0#usize
             if ((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8) then ok none
             else v4.quoted mem host h { cast := ac, link := cast } unit) := by
        unfold v4.held; rw [hot, bind_ok]; dsimp only; rw [hac, bind_ok]
        cases hcc : ac with
        | Not => exact absurd hcc hac_not
        | Acquiring => exact absurd hcc hac_acq
        | Ours | Broadcast | Multicast =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hicmp_n, hp1, bne_self_eq_false, hmsg_op, hcsum_op]
      by_cases hbad : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
      · have hnia : ¬ IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) := by
          intro hia
          obtain ⟨hcv, h8, _⟩ := hia.2.2 none
          unfold control4 at hcv h8; rw [hmsg_wlen] at h8
          have hlt8_f : ¬ (Slice.len msg < 8#usize) := by change ¬ (msg.length < 8); omega
          have hcs0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
          simp [hlt8_f, hcs0] at hbad
        exact ⟨none, by rw [hstep_icmp, hbad]; simp only [↓reduceIte], Or.inr ⟨hp1v, fun h => hnia h.1⟩⟩
      have hbad_f' : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = false := Bool.eq_false_iff.mpr hbad
      have hbad_f := hbad_f'
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hbad_f
      have h8m : 8 ≤ msg.length := by have : ¬ (msg.length < 8) := hbad_f.1; omega
      have h8 : 8 ≤ (payload4 (wire unit.val)).length := by omega
      have hcv : ChecksumVerifies (payload4 (wire unit.val)) := hcsum_cv.mp (by rw [hbad_f.2]; rfl)
      obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
      have hbt0 : byteAt (payload4 (wire unit.val)) 0 = kind.val := by
        rw [← hmsg_w, hkind_eq]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
      by_cases hkerr : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
      · have htk : byteAt (payload4 (wire unit.val)) 0 = 3 ∨
            byteAt (payload4 (wire unit.val)) 0 = 11 ∨ byteAt (payload4 (wire unit.val)) 0 = 12 := by
          rcases hkerr with e | e | e <;> [left; (right; left); (right; right)] <;> rw [hbt0, e] <;> rfl
        have hcond_f : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = false := by
          rcases hkerr with rfl | rfl | rfl <;> decide
        obtain ⟨ou, hou, hq_out⟩ := ok_of_spec
          (quoted_spec mem c e4 e6 g4 g6 hok host s4 hs4 hs4le hs4eq h
            { cast := ac, link := cast } unit (wire unit.val) rfl hwf hhl htl httl hsrc hdst
            h8 hac_not haddr hours hbc)
        cases ou with
        | none =>
          have heq4_some : errorQuote4 (icmp4Message (payload4 (wire unit.val))) = some ((payload4 (wire unit.val)).drop 8) := by
            unfold icmp4Message errorQuote4; rcases htk with h | h | h <;> simp [h]
          have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) .none := by
            rintro ⟨_, q0, pr0, heq4, hqp0, hup0⟩
            rw [heq4_some, Option.some.injEq] at heq4; subst heq4
            have hpr1 : pr0 = 1 := hq_out pr0 hqp0
            simp [hostOf, RfcFormIpReading.ipHostOf, hpr1] at hup0
          exact ⟨none, by rw [hstep_icmp, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte, hkind_op, bind_ok, hcond_f, hou],
            Or.inr ⟨hp1v, hri_none⟩⟩
        | some u =>
          obtain ⟨pr, spec_e, te, hqp, hpr_ne1, hsp_e, _, hrup⟩ := hq_out
          have hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) := by
            refine ⟨hacc, hp1v, fun _ => ⟨hcv, h8, Or.inl ⟨?_, ?_⟩⟩⟩
            · change icmpError4 (byteAt (payload4 (wire unit.val)) 0) = true
              rcases htk with e | e | e <;> simp [icmpError4, e]
            · change byteAt (payload4 (wire unit.val)) 0 ≠ 4; omega
          have heq4_some : errorQuote4 (icmp4Message (payload4 (wire unit.val))) = some ((payload4 (wire unit.val)).drop 8) := by
            unfold icmp4Message errorQuote4; rcases htk with h | h | h <;> simp [h]
          have hri_err : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast)
              (.error pr (error4 (wire unit.val) spec_e ((payload4 (wire unit.val)).drop 8))) :=
            ⟨hia, by simp [hostOf, RfcFormIpReading.ipHostOf, hpr_ne1], (payload4 (wire unit.val)).drop 8,
              heq4_some, hqp, spec_e, hsp_e, rfl⟩
          obtain ⟨d_m, hdm, hdm_pay⟩ := hmean_ex
          obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
            specDest_choice c e4 e6 g4 g6 hok (wire unit.val) hwf.1 (castOf cast) haddr d_m hdm
          refine ⟨some u, by rw [hstep_icmp, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte, hkind_op, bind_ok, hcond_f, hou],
            hwf, hclean, haddr, fun _ _ heq => by rw [heq] at hrup; exact False.elim hrup,
            Or.inr ⟨hp1v, hia, _, hri_err, ⟨pr, _, rfl, hrup⟩, fun t st =>
              answer4_of_error_kind c e4 e6 g4 g6 t st (wire unit.val) (castOf cast)
                d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c h8 htk⟩⟩
      · have hcond_t : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = true := by
          have hne3 : kind ≠ 3#u8 := fun e => hkerr (Or.inl e)
          have hne11 : kind ≠ 11#u8 := fun e => hkerr (Or.inr (Or.inl e))
          have hne12 : kind ≠ 12#u8 := fun e => hkerr (Or.inr (Or.inr e))
          simp [hne3, hne11, hne12]
        have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) .none := by
          have hne3 : byteAt (payload4 (wire unit.val)) 0 ≠ 3 := fun e => hkerr (Or.inl (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl)))
          have hne11 : byteAt (payload4 (wire unit.val)) 0 ≠ 11 := fun e => hkerr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))))
          have hne12 : byteAt (payload4 (wire unit.val)) 0 ≠ 12 := fun e => hkerr (Or.inr (Or.inr (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))))
          rintro ⟨_, q0, pr0, heq4, _, _⟩
          rw [errorQuote4_icmp4Message_ne _ hne3 hne11 hne12] at heq4; cases heq4
        exact ⟨none, by rw [hstep_icmp, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte, hkind_op, bind_ok, hcond_t],
          Or.inr ⟨hp1v, hri_none⟩⟩
    · have hp1v : v4Protocol (wire unit.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; rfl))
      have htl_le : h.total_len.val ≤ unit.length := by
        have hlen : unit.length = (wire unit.val).length := (wire_length unit.val).symm
        rw [htl, hlen]; exact hwf.2.2.2.2.1
      obtain ⟨pkt, hpkt_op, hpkt_eq, _⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) unit
            { «end» := h.total_len } ⦃ sl => sl.val = unit.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
        step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
      have hpkt_w : wire pkt.val = datagram4 (wire unit.val) := by
        rw [hpkt_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
      obtain ⟨dg, hdg, hdg_pkt, hdg_link, spec_d, ifaces, hsp_d, hif_d, hrdg⟩ :=
        datagram_spec mem c e4 e6 g4 g6 hok host s4 hs4 hs4le hs4eq h ac cast pkt
          (wire unit.val) hwf hwh hp1v hpkt_w hhl htl hsrc hdst hac_not hac_acq haddr hours hbc
      have hheld_ok : v4.held mem host cast unit = ok (some (.Upward (.Transport h.protocol dg))) := by
        unfold v4.held; rw [hot, bind_ok]; dsimp only; rw [hac, bind_ok]
        have hp1_ne : (h.protocol != 1#u8) = true := bne_iff_ne.mpr hp1
        cases hcc : ac with
        | Not => exact absurd hcc hac_not
        | Acquiring => exact absurd hcc hac_acq
        | Ours | Broadcast | Multicast =>
          rw [hcc] at hdg
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hicmp_n, hp1_ne, hpkt_op, hdg]
      refine ⟨some (.Upward (.Transport h.protocol dg)), hheld_ok, hwf, hclean, haddr,
        fun _ _ heq => by injection heq with heq; injection heq with _ heq; subst heq; exact ⟨by rw [hdg_pkt]; exact hpkt_w, hdg_link⟩,
        Or.inl ⟨hp1v, .transport (v4Protocol (wire unit.val))
          (received4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) spec_d ifaces), ?_, ?_⟩⟩
      · exact ⟨hacc, rfl, hp1v, by simp [hostOf, RfcFormIpReading.ipHostOf, hp1v], spec_d, ifaces, hsp_d, hif_d, rfl⟩
      · exact ⟨v4Protocol (wire unit.val), _, rfl, hpr, hrdg⟩

/-- Pure ICMPv4 Time Exceeded (code 1) datagram witness for `v4_expirable_of_zero`
(used in `IpInv.reasmV4Ok` for unconditional `Recoverable`). -/
theorem v4_time_exceeded_witness (src dst : U32) (ttl : U8) (quote : Bytes)
    (hq_len : 20 ≤ quote.length ∧ quote.length ≤ 68)
    (hq_v4 : v4Version quote = 4) (hq_ihl : v4Ihl quote ≥ 5) (hq_hl : quote.length ≥ v4HeaderLen quote) :
    ∃ (out : Ipv4Datagram) (bout : Bytes),
      Ipv4Encodes out bout ∧ Ipv4Whole out ∧
      out.header.ihl.toNat = 5 ∧ out.header.totalLength.toNat = 28 + quote.length ∧
      out.header.tos.toNat = 0 ∧ out.header.df = true ∧ out.header.mf = false ∧
      out.header.fragmentOffset.toNat = 0 ∧ out.header.ttl.toNat = ttl.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = src.bv ∧ out.header.dst = dst.bv ∧
      bout.length = 28 + quote.length ∧
      ipv4Meaning bout false true = some out ∧
      Icmp4Encodes (.timeExceeded 1 quote) out.payload ∧
      v4Version bout = 4 ∧ source4 bout = natBytes 4 src.val ∧
      destination4 bout = natBytes 4 dst.val ∧ v4Tos bout = 0 := by
  let raw : List U8 :=
    [11#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ quote.map (fun b => (⟨b.toBitVec⟩ : U8))
  let csum : Nat := Wire.internetChecksum raw
  let m : List U8 :=
    [11#u8, 1#u8, Wire.byte (csum / 256), Wire.byte csum, 0#u8, 0#u8, 0#u8, 0#u8] ++
    quote.map (fun b => (⟨b.toBitVec⟩ : U8))
  have hmlen : m.length = 8 + quote.length := by dsimp only [m]; simp; omega
  have hdrop8 : (wire m).drop 8 = quote := by
    let hd8 : List U8 := [11#u8, 1#u8, Wire.byte (csum / 256), Wire.byte csum, 0#u8, 0#u8, 0#u8, 0#u8]
    have hhd_len : (wire hd8).length = 8 := by simp [hd8, wire]
    have h1 : wire m = wire hd8 ++ quote.map (fun b => UInt8.ofBitVec b.toBitVec) := by
      dsimp only [m, hd8]; simp only [wire, List.map_append, List.map_cons, List.map_nil, List.map_map,
        List.cons_append, List.nil_append]; rfl
    rw [h1, ← hhd_len, List.drop_left]
    exact List.map_id quote
  have hlen : (wire m).length = 8 + quote.length := by dsimp only [m]; simp [wire]; omega
  have hb0 : byteAt (wire m) 0 = 11 := rfl
  have hb1 : byteAt (wire m) 1 = 1 := rfl
  have hraw_eq : overwrite (wire m) 2 [0, 0] = wire raw := by simp [overwrite, m, raw, wire]
  have htoW : toWire (wire raw) = raw := by
    change toWire (IpCodecWire.octets raw) = raw; exact IpCodecWire.toWire_octets raw
  have hwith : withChecksum (wire m) 2 = wire m := by
    unfold withChecksum
    rw [hraw_eq]; dsimp only; rw [htoW]
    have hnat2 : natBytes 2 csum = [UInt8.ofBitVec (Wire.byte (csum / 256)).bv, UInt8.ofBitVec (Wire.byte csum).bv] := by
      have hlt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum raw); omega
      unfold natBytes; rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil]
      congr 1
      · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
        simp only [Nat.reduceSub, Nat.pow_one, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, UScalar.bv_toNat, Wire.byte_val]
        omega
      · congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
        simp only [Nat.reduceSub, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, UScalar.bv_toNat, Wire.byte_val]
        omega
    rw [show Wire.internetChecksum raw = csum from rfl, hnat2]
    simp [overwrite, m, raw, wire]
  have hcv : ChecksumVerifies (wire m) :=
    IcmpWrite.checksum_verifies_of_withChecksum (wire m) 2 rfl (by omega) hwith.symm
  have hnoerr : ∀ e, ¬ Icmp4HasError (wire m) e := by
    intro e he
    cases e with
    | truncated =>
      unfold Icmp4HasError icmpType at he; rw [hb0, hlen] at he
      rw [show icmp4MinLength 11 = 8 by decide] at he
      omega
    | badChecksum => exact he.2 hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [hb0] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmp4CodeZeroTypes icmpType at he; rw [hb0] at he; simp at he
    | shortQuote =>
      unfold Icmp4HasError icmpType at he
      rw [hb0, hdrop8] at he
      simp only [show ¬ (11 = 12 ∧ icmpCode (wire m) = 0 ∧ byteAt (wire m) 4 = 0 ∧ v4Ihl quote = 4) by omega, ↓reduceIte] at he
      omega
  have hmean : icmp4Meaning (wire m) = some (.timeExceeded 1 quote) := by
    unfold icmp4Meaning icmpType icmpCode; dsimp only
    rw [hb0, hb1, hdrop8, show icmp4MinLength 11 = 8 by decide]
    simp only [show ¬ (wire m).length < 8 by omega, ↓reduceIte]; rfl
  have hunused : ∀ k ∈ icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)), byteAt (wire m) k = 0 := by
    intro k hk
    have : icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)) = [4, 5, 6, 7] := by
      unfold icmp4UnusedOctets icmpType icmpCode; rw [hb0, hb1]; rfl
    rw [this] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rfl
  have hicmp_enc : Icmp4Encodes (.timeExceeded 1 quote) (wire m) :=
    ⟨hnoerr, hmean, hwith.symm, hunused, ⟨hq_len.1, hq_v4, hq_ihl, hq_hl⟩, show (1 : BitVec 8).toNat ≤ 1 by decide⟩
  let tot : Nat := 28 + quote.length
  let s : List U8 := (core.num.U32.to_be_bytes src).val
  let dd : List U8 := (core.num.U32.to_be_bytes dst).val
  let H := Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 0#u8 0#u8 s dd []
  let hcsum : Nat := Wire.internetChecksum H
  have hhcsum_lt : hcsum < 65536 := by unfold hcsum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum H); omega
  let bout : Bytes := wire (Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (hcsum / 256)) (Wire.byte hcsum) s dd []) ++ wire m
  obtain ⟨d, henc, htos, _, _, hdf, hmf, hfo, httl, hpr, hsrc, hdst, hpay⟩ :=
    Ipv4Encode.encodes_of 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (hcsum / 256)) (Wire.byte hcsum) s dd []
      (wire m) true false 0 (by simp [s]) (by simp [dd]) (by simp) (by simp) (by decide)
      (by simp only [Wire.byte_val, wire_length, hmlen, List.length_nil, Nat.add_zero]; dsimp only [tot]; omega)
      (by decide) (by omega) (fun h => by cases h)
      (by simp only [Wire.byte_val]; change (hcsum / 256) % 256 * 256 + hcsum % 256 = hcsum; omega)
      (by simp [frameIpv4Options]) (by intro k hk; simp [frameIpv4Options] at hk)
      (by simp [frameIpv4Options, Ipv4Options.walkOk])
  have hbe_s : beNat (wire s) 0 4 = src.val := by
    simp only [s, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt src)
  have hbe_d : beNat (wire dd) 0 4 = dst.val := by
    simp only [dd, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt dst)
  have hmf_f := Ipv4Write.meaning_fields henc.2.2.2.2
  have hihl5 : d.header.ihl.toNat = 5 := by
    rw [hmf_f.1, BitVec.toNat_ofNat]
    have : v4Ihl bout = 5 := by unfold v4Ihl bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
    change v4Ihl bout % 2 ^ 4 = 5
    rw [this]
  have hblen : bout.length = 28 + quote.length := by
    simp only [bout, List.length_append, wire_length, Ipv4Encode.hdrList, List.length_cons, List.length_nil,
      show s.length = 4 by simp [s], show dd.length = 4 by simp [dd], hmlen]
    omega
  have htl_eq : d.header.totalLength.toNat = 28 + quote.length := by
    rw [hmf_f.2.1, BitVec.toNat_ofNat]
    change v4TotalLength bout % 2 ^ 16 = 28 + quote.length
    have h1 : v4TotalLength bout = bout.length := henc.2.1.symm
    rw [h1, hblen]
    exact Nat.mod_eq_of_lt (by omega)
  have hmean_ft : ipv4Meaning bout false true = some d := by
    have hmean_t : ipv4Meaning bout true = some d := henc.2.2.2.2
    have hopt_nil : slice bout 20 (v4HeaderLen bout - 20) = [] := by
      have : v4HeaderLen bout = 20 := by
        unfold v4HeaderLen v4Ihl bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
      rw [this]; unfold slice; simp
    unfold ipv4Meaning at hmean_t ⊢; dsimp only at hmean_t ⊢
    rw [hopt_nil] at hmean_t ⊢
    simpa [frameIpv4Options, interpretAll] using hmean_t
  have hv4_b : v4Version bout = 4 := by
    unfold v4Version bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
  have htos_b : v4Tos bout = 0 := by
    unfold v4Tos bout; simp [Ipv4Encode.hdrList, byteAt, wire]
  have hsrc_b : source4 bout = natBytes 4 src.val := by
    unfold source4 slice bout
    simp only [Ipv4Encode.hdrList, List.cons_append, List.nil_append, wire, List.map_append, List.map_cons, List.append_assoc]
    rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
    have h4 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s).length = 4 := by simp [s]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact u32_to_be_bytes_wire src
  have hdst_b : destination4 bout = natBytes 4 dst.val := by
    unfold destination4 slice bout
    simp only [Ipv4Encode.hdrList, List.cons_append, List.nil_append, wire, List.map_append, List.map_cons, List.append_assoc]
    rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
    have h4 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s).length = 4 := by simp [s]
    have h4' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) dd).length = 4 := by simp [dd]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, h4, show (4 : Nat) - 4 = 0 from rfl, List.drop_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact u32_to_be_bytes_wire dst
  refine ⟨d, bout, henc, ⟨hfo, hmf⟩, hihl5, htl_eq, htos, hdf, hmf, hfo, httl, hpr,
    BitVec.eq_of_toNat_eq (by rw [hsrc]; change beNat (wire s) 0 4 = src.val; exact hbe_s),
    BitVec.eq_of_toNat_eq (by rw [hdst]; change beNat (wire dd) 0 4 = dst.val; exact hbe_d),
    hblen, hmean_ft, by rw [hpay.1]; exact hicmp_enc, hv4_b, hsrc_b, hdst_b, htos_b⟩

/-- Unconditional `V4ExpirableWith` witness for any IPv4 reassembly entry whose
offset-zero fragment (if present) satisfies `SlotMatches` (proving `IpInv.reasmV4Ok`). -/
theorem v4_expirable_of_zero
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (r : FictionetSpec.Ip.Host.Reassembly) (src dst : U32) (prot : U8)
    (hz_inv : ∀ z, r.zero = some z →
      z.invoking.take (v4HeaderLen z.invoking) = z.header ∧
      V4HeaderTrusted z.invoking ∧
      v4FragmentOffset z.invoking = 0 ∧
      v4MF z.invoking = true ∧
      20 ≤ v4HeaderLen z.invoking ∧ v4HeaderLen z.invoking ≤ 60 ∧
      v4TotalLength z.invoking = z.invoking.length ∧
      source4 z.invoking = natBytes 4 src.val ∧
      destination4 z.invoking = natBytes 4 dst.val ∧
      destined4 (hostOf c e4 e6 g4 g6) (destination4 z.invoking) = true ∧
      v4Protocol z.invoking = prot.val)
    (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (hp : PathsInv c redir st) :
    IpLayerReassemble.V4ExpirableWith (hostOf c e4 e6 g4 g6) st (OwedFrameOk c e4 e6 g4 g6 redir) r := by
  cases hz : r.zero with
  | none => exact Or.inl (Or.inl hz)
  | some z =>
    cases hab : r.abandoned with
    | true => exact Or.inl (Or.inr (Or.inl hab))
    | false =>
      have hmtu := hostOf_mtu4_ge_576 hok
      obtain ⟨htake, htrust, hfo0, hmf1, hhl20, hhl60, htl_len, hsrc4, hdst4, hdest4, hpr⟩ := hz_inv z hz
      have hdst4_hdr : destination4 z.header = natBytes 4 dst.val := by
        rw [← htake]; unfold destination4 slice
        have : (z.invoking.take (v4HeaderLen z.invoking)).drop 16 = (z.invoking.drop 16).take (v4HeaderLen z.invoking - 16) := by
          rw [List.drop_take]
        rw [this, List.take_take, Nat.min_eq_left (by omega)]
        exact hdst4
      by_cases hsupp : Icmp4ErrorSuppressed false
          (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
          ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩
      · exact Or.inl (Or.inr (Or.inr ⟨z, hz, Or.inl hsupp⟩))
      by_cases hdir_d : (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast (addr4 (destination4 z.header))
      · exact Or.inl (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inl hdir_d)⟩))
      have hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = src.bv := by
        have := congrArg addr4 hsrc4; rw [addr4_natBytes] at this
        unfold addr4 source4 at this; rw [beNat_slice4] at this; exact this
      have hdst_bv : BitVec.ofNat 32 (v4Dst z.invoking) = dst.bv := by
        have := congrArg addr4 hdst4; rw [addr4_natBytes] at this
        unfold addr4 destination4 at this; rw [beNat_slice4] at this; exact this
      by_cases hroute : ∃ (e : Cidr4) (nh : U32), e ∈ e4 ∧ hop4For c e4 redir e.address src 0#u8 = some nh
      · obtain ⟨e_src, nh, he_mem, hhop⟩ := hroute
        have hloc_s : IsLocal4 e4 e_src.address := ⟨e_src, he_mem, rfl⟩
        let quote := z.invoking.take (v4HeaderLen z.invoking + 8)
        have hq_len : 20 ≤ quote.length ∧ quote.length ≤ 68 := by
          simp only [quote, List.length_take]; have := htrust.2.2.2.1; omega
        have hq_v4 : v4Version quote = 4 := by
          unfold v4Version quote byteAt; simp [List.getElem?_take, show 0 < v4HeaderLen z.invoking + 8 by omega]; exact htrust.2.1
        have hq_ihl : v4Ihl quote ≥ 5 := by
          unfold v4Ihl quote byteAt; simp [List.getElem?_take, show 0 < v4HeaderLen z.invoking + 8 by omega]; exact htrust.2.2.1
        have hq_hl : quote.length ≥ v4HeaderLen quote := by
          have hihl_q : v4Ihl quote = v4Ihl z.invoking := by
            unfold v4Ihl quote byteAt; simp [List.getElem?_take, show 0 < v4HeaderLen z.invoking + 8 by omega]
          unfold v4HeaderLen; rw [hihl_q]
          simp only [quote, List.length_take]
          have := htrust.2.2.2.1; unfold v4HeaderLen at *; omega
        obtain ⟨out, bout, henc, hwh_o, hihl_o, htl_o, htos_o, hdf_o, hmf_o, hfo_o, httl_o, hpr_o, hsrc_o, hdst_o,
            hblen, hmean_o, hx_o, hv4_b, hsrc4_b, hdst4_b, htos_v⟩ :=
          v4_time_exceeded_witness e_src.address src c.hop_limit quote hq_len hq_v4 hq_ihl hq_hl
        let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, bout, 0⟩
        have hfh_all : ∀ st', PathsInv c redir st' →
            FirstHop (hostOf c e4 e6 g4 g6) st' (Whole.key4 bout) f.nextHop ∧
            ∃ st'', CacheAfterSend (hostOf c e4 e6 g4 g6) st' (Whole.key4 bout) f.nextHop st'' ∧ PathsInv c redir st'' := by
          intro st' hp'
          have hk_b : Whole.key4 bout = ⟨false, natBytes 4 e_src.address.val, natBytes 4 src.val, 0⟩ := by
            unfold Whole.key4; rw [hsrc4_b, hdst4_b, htos_v]
          rw [hk_b]
          have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 redir st' hp' e_src.address src 0#u8
          rw [hhop] at hfh; exact hfh
        have hnot6 : decide (bout.length ≥ 40 ∧ byteAt bout 0 / 16 = 6) = false := by
          have hv4 : byteAt bout 0 / 16 = 4 := hv4_b
          simp [hv4]
        have hok_f : OwedFrameOk c e4 e6 g4 g6 redir f := by
          unfold OwedFrameOk; simp only [f, hnot6, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, trivial, fun _ => ⟨⟨out, hmean_o, hdf_o, hmf_o, hfo_o⟩, hv4_b⟩, hfh_all⟩
        obtain ⟨hnb_s, hlt14_s, hne0_s, hne127_s⟩ := local4_facts c e4 e6 g4 g6 hok e_src.address hloc_s
        have hsrc_ok : ¬ v4IsThisNetwork src.bv ∧ ¬ v4IsLoopback src.bv := by
          constructor
          · intro h0; apply hsupp; unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
            left; right; right; right; right; right; right; right; left; rw [hsrc_bv]; exact h0
          · intro h127; apply hsupp; unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
            left; right; right; right; right; right; right; right; right; left; rw [hsrc_bv]; exact h127
        have hown_src : (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress out.header.src := by
          rw [hsrc_o]; show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 e_src.address.val) = true
          rw [local4_hostOf_iff]; exact hloc_s
        have hmay_send : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out := by
          refine ⟨by rw [httl_o]; have := hok.2.2.1; omega,
            Or.inl ⟨hown_src,
              by unfold v4IsThisNetwork; rw [hsrc_o]; change ¬ e_src.address.val / 2 ^ 24 = 0; omega,
              by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_s (Or.inl (by simpa using e)),
              by rw [hsrc_o]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 e_src.address.val) = true
                 rw [broadcast4_hostOf_iff]; intro h1; exact hnb_s (Or.inr (Or.inr h1)),
              by unfold v4IsMulticast; rw [hsrc_o]; change ¬ e_src.address.val / 2 ^ 28 = 14; omega⟩,
            by rw [hdst_o]; exact hsrc_ok.1,
            fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; change ¬ e_src.address.val / 2 ^ 24 = 127; omega,
              by rw [hdst_o]; exact hsrc_ok.2⟩,
            fun h => by cases h⟩
        have hndir_dst : ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast (BitVec.ofNat 32 (v4Dst z.invoking)) := by
          rw [hdst_bv]; rw [hdst4_hdr, addr4_natBytes] at hdir_d; exact hdir_d
        have hq_spec : Icmp4Quote z.invoking quote :=
          ⟨List.take_prefix _ _, by simp [quote]⟩
        have herr_resp : Icmp4ErrorResponse (errorContext4 (hostOf c e4 e6 g4 g6) (hostOf c e4 e6 g4 g6).upper4)
            ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩
            .reassemblyTimeout out (.timeExceeded 1 quote) :=
          ⟨Or.inl htrust, (fun h _ => by cases h), hsupp, hndir_dst, hown_src, hmay_send,
            hwh_o, ⟨bout, henc⟩, hpr_o, by rw [hdst_o, hsrc_bv], hx_o,
            ⟨hfo0, hmf1, quote, rfl⟩, hq_spec⟩
        have hcar : Carries4Reply (min (hostOf c e4 e6 g4 g6).mtu4 (st.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key4Datagram out))) out [f] := by
          left; refine ⟨f, rfl, ⟨henc, by rw [htos_o]⟩, ?_⟩
          rw [sendLimit_hostOf]
          simp only [show (Whole.key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
          dsimp only [f]; omega
        exact Or.inr ⟨[f], z, out, .timeExceeded 1 quote, by simp, fun f' hf' => by simp at hf'; subst hf'; exact hok_f,
          hz, hab, hcar, herr_resp⟩
      · -- No `e ∈ e4` has `hop4For c e4 redir e.address src 0 = some nh` → NO `FirstHop` for ANY `out`!
        refine Or.inl (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr fun out x herr => ?_)⟩))
        have hown : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 out.header.src.toNat) = true := herr.2.2.2.2.1
        let hsrc_u : U32 := UScalar.ofNat out.header.src.toNat (by have := out.header.src.isLt; change out.header.src.toNat ≤ 4294967295; omega)
        have hloc_u : IsLocal4 e4 hsrc_u := (local4_hostOf_iff c e4 e6 g4 g6 hsrc_u).mp (by simpa [hsrc_u] using hown)
        obtain ⟨e_src, he_mem, he_addr⟩ := hloc_u
        have hnone_e : hop4For c e4 redir e_src.address src 0#u8 = none := by
          cases hh : hop4For c e4 redir e_src.address src 0#u8 with
          | none => rfl
          | some nh => exact absurd ⟨e_src, nh, he_mem, hh⟩ hroute
        have hdst_o : out.header.dst = BitVec.ofNat 32 (v4Src z.invoking) := herr.2.2.2.2.2.2.2.2.2.1
        have hk_eq : Whole.key4Datagram out = ⟨false, natBytes 4 e_src.address.val, natBytes 4 src.val, out.header.tos.toNat⟩ := by
          unfold Whole.key4Datagram; rw [he_addr, hdst_o, hsrc_bv]; simp [hsrc_u]
        rw [hk_eq]
        exact no_firstHop4_any_tos c e4 e6 g4 g6 redir st hp e_src.address src 0#u8 hnone_e out.header.tos.toNat

end IpLayerV4
