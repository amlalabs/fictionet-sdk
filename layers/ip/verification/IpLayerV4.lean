import IpLayerSend
import Ipv4Decode
import Ipv4Rejoin
import IcmpHeaderRfc

/-! # IPv4 receive, ICMPv4, and refusal of the IP layer against `rfc/ip`

Proves:
* `taken_spec`: `v4.taken p` accepts iff `WellFormed4 (wire p.val) ∧ Clean4 (wire p.val)`;
* `addressed4_spec`: `v4.Host.addressed4` matches `Addressed4 (hostOf c e4 e6)`;
* `v4_send_spec`: `v4.send` builds an `Ipv4Encodes` + `Icmp4Encodes` frame satisfying
  `Carries4` and `OwedFrameOk`, preserving `IpInv`;
* `v4_arrive_spec`: `v4.arrive` refines `Whole.Step.recv4` / `Whole.Step.icmp4` (and
  uses `Calls.Owes` room when the ICMP queue is full on an Echo Request);
* `v4_refused_spec`: `v4.refused` refines `Whole.Step.handBack4` (`HandBack4`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

open scoped Classical

/-! ## `castOf` and upward reading for IPv4 -/

/-- The `rfc/ip` link classification of `LinkCast`. -/
def castOf : fictionet_interface_packets.LinkCast → StackBoundary.LinkCast
  | .Unicast => .unicast
  | .Multicast => .multicast
  | .Broadcast => .broadcast

/-- The `rfc/ip` specific destination read off the layer's `Specific`. -/
def specOf (dst : List UInt8) : fictionet_interface_datagrams.Specific → Option (List UInt8)
  | .Destination => some dst
  | .Own4 a => some (wire a.val)
  | .Unknown => none

/-- How an IPv4 `Datagram (Slice U8)` stands for `rfc/ip`'s `Received`. -/
def ReadDatagram4 (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (r : FictionetSpec.Ip.Host.Received) : Prop :=
  let w := wire d.packet.val
  r.source = source4 w ∧
  r.destination = destination4 w ∧
  r.specificDestination = specOf (destination4 w) d.specific ∧
  r.bytes = slice w d.start.val (d.end.val - d.start.val) ∧
  r.options = passedOptions4 w ∧
  r.tos = UInt8.ofNat (v4Tos w) ∧
  r.replyAllowed = d.reply_allowed ∧
  r.directedBroadcast = d.directed_broadcast ∧
  r.link = castOf d.link ∧
  r.sourceDirectedBroadcast = d.source_directed_broadcast ∧
  r.fromOutside = d.from_outside ∧
  r.sourceAnycast = d.source_anycast

/-- How an IPv4 `Errored (Slice U8)` stands for `rfc/ip`'s `Error`. -/
def ReadError4 (e : fictionet_interface_datagrams.Errored (Slice U8))
    (r : FictionetSpec.Ip.Host.Error) : Prop :=
  let w := wire e.packet.val
  let bytes := slice w e.start.val (e.end.val - e.start.val)
  20 ≤ e.start.val ∧
  e.start.val + 8 ≤ e.upper.val ∧
  e.upper.val ≤ e.end.val ∧
  e.end.val = e.packet.length ∧
  byteAt w 0 / 16 = 4 ∧
  r.control.ipv6 = false ∧
  r.control.source = source4 w ∧
  r.control.destination = destination4 w ∧
  r.control.hopLimit = e.hop_limit.val ∧
  r.control.fragmentHeader = e.fragment_header ∧
  r.control.header = slice w 0 e.start.val ∧
  r.control.specDest = specOf (destination4 w) e.specific ∧
  r.control.bytes = bytes ∧
  r.protocol = e.protocol.val ∧
  r.originalHeader = slice w (e.start.val + 8) (e.upper.val - (e.start.val + 8)) ∧
  r.quoted = slice w e.upper.val (e.end.val - e.upper.val) ∧
  r.message = .v4 (icmp4Message bytes)

private theorem slice_idx_ok (s : Slice U8) (k : Usize) (n : Nat) (hkn : k.val = n) (hk : n < s.length) :
    ∃ b, Slice.index_usize s k = ok b ∧ b = s.val[n]'(by simpa [Slice.length] using hk) := by
  have hk' : k.val < s.val.length := by simpa [Slice.length, hkn] using hk
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (show Slice.index_usize s k ⦃ b => b = s.val[k.val]'hk' ⦄ by
    step with Slice.index_usize_spec s k hk' as ⟨b, hb⟩; exact hb)
  exact ⟨b, hb, hbv.trans (by congr 1)⟩

/-- How an IPv4 `Up` record stands for `Whole.Up`. -/
def ReadUp4 :
    fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) →
    Whole.Up → Prop
  | .Upward (.Transport pr d), .upward (.transport pr' r) =>
      pr.val = pr' ∧ ReadDatagram4 d r
  | .Upward (.Error pr e), .upward (.error pr' r) =>
      pr.val = pr' ∧ ReadError4 e r
  | _, _ => False

/-! ## `v4.taken`: `ipv4.decode p .Deliver` = `WellFormed4 ∧ Clean4` -/

private theorem wire_drop_take_20 (p : List U8) (hl : Nat) :
    (wire (p.take hl)).drop 20 = slice (wire p) 20 (hl - 20) := by
  rw [wire_take]
  simp only [slice]
  rw [List.drop_take]

private theorem frameIpv4Options_tlv_len_aux (n : Nat) :
    ∀ (area : Bytes), area.length ≤ n →
    ∀ (pos p t len : Nat) (d : Bytes),
      (p, RawOption.tlv t len d) ∈ (frameIpv4Options pos area).items →
      len ≥ 2 ∧ d.length = len - 2 := by
  induction n with
  | zero =>
    intro area hlen pos p t len d hmem
    have : area = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [frameIpv4Options] at hmem
  | succ n ih =>
    intro area hlen pos p t len d hmem
    cases area with
    | nil => simp [frameIpv4Options] at hmem
    | cons b rest =>
      unfold frameIpv4Options at hmem
      split_ifs at hmem with h0 h1
      · simp at hmem
      · simp only [List.mem_cons] at hmem
        rcases hmem with h | h
        · cases h
        · exact ih rest (by simp at hlen; omega) (pos + 1) p t len d h
      · cases rest with
        | nil => simp at hmem
        | cons l bs =>
          dsimp only at hmem
          split at hmem
          · simp at hmem
          · simp only [List.mem_cons] at hmem
            rcases hmem with h | h
            · injection h with _ hraw; injection hraw with _ hlen_eq hd_eq
              subst hlen_eq; subst hd_eq
              simp only [List.length_take]
              omega
            · exact ih (bs.drop (l.toNat - 2)) (by simp at hlen ⊢; omega) (pos + l.toNat) p t len d h

private theorem decodeIpv4Option_incompleteRoute (pos : Nat) (r : RawOption)
    (htlv : ∀ t len d, r = .tlv t len d → len ≥ 2 ∧ d.length = len - 2)
    (hok : ipv4OptionErrors pos r = []) :
    (decodeIpv4Option r).incompleteRoute = Ipv4Options.openRoute r := by
  cases r with
  | single k =>
    cases k <;> simp [decodeIpv4Option, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
  | tlv t len d =>
    obtain ⟨hge2, hdlen⟩ := htlv t len d rfl
    unfold decodeIpv4Option
    by_cases h130 : t = 130 ∧ len = 11
    · simp [h130, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
    · by_cases h136 : t = 136 ∧ len = 4
      · simp [h130, h136, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
      · by_cases h148 : t = 148
        · simp [h130, h136, h148, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
        · by_cases h68 : t = 68
          · simp [h130, h136, h148, h68, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
          · by_cases h131 : t = 131
            · subst h131
              have hroute : len ≥ 3 ∧ (len - 3) % 4 = 0 := by
                unfold ipv4OptionErrors at hok; dsimp only at hok
                by_contra hbad
                split_ifs at hok <;> simp_all
              have hrl : routeLen (addrList (d.drop 1)) = len := by
                unfold routeLen addrList
                simp only [List.length_map, List.length_range, List.length_drop, hdlen]
                omega
              simp only [h130, h136, h148, h68, ↓reduceIte,
                Ipv4Option.incompleteRoute, Ipv4Options.openRoute, true_or, true_and, hrl]
            · by_cases h137 : t = 137
              · subst h137
                have hroute : len ≥ 3 ∧ (len - 3) % 4 = 0 := by
                  unfold ipv4OptionErrors at hok; dsimp only at hok
                  by_contra hbad
                  split_ifs at hok <;> simp_all
                have hrl : routeLen (addrList (d.drop 1)) = len := by
                  unfold routeLen addrList
                  simp only [List.length_map, List.length_range, List.length_drop, hdlen]
                  omega
                simp only [h130, h136, h148, h68, h131, ↓reduceIte,
                  Ipv4Option.incompleteRoute, Ipv4Options.openRoute, or_true, true_and, hrl]
              · by_cases h7 : t = 7
                · simp [h130, h136, h148, h68, h131, h137, h7,
                    Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
                · simp [h130, h136, h148, h68, h131, h137, h7,
                    Ipv4Option.incompleteRoute, Ipv4Options.openRoute]

private theorem interpretAll_any_incompleteRoute (items : List (Nat × RawOption))
    (os : List (Nat × Ipv4Option)) (hi : interpretAll items = .ok os)
    (htlv : ∀ pos t len d, (pos, RawOption.tlv t len d) ∈ items → len ≥ 2 ∧ d.length = len - 2) :
    os.any (fun o => o.2.incompleteRoute) = items.any (fun i => Ipv4Options.openRoute i.2) := by
  induction items generalizing os with
  | nil => simp [interpretAll] at hi; subst hi; rfl
  | cons hd tl ih =>
    rcases hd with ⟨pos, r⟩
    unfold interpretAll at hi
    simp only [Bind.bind, Except.bind] at hi
    cases h1 : interpretIpv4Option pos r with
    | error e => rw [h1] at hi; cases hi
    | ok o =>
      rw [h1] at hi
      cases h2 : interpretAll tl with
      | error e => rw [h2] at hi; cases hi
      | ok rest =>
        rw [h2] at hi; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hi
        subst os
        have hok : ipv4OptionErrors pos r = [] ∧ o = decodeIpv4Option r := by
          unfold interpretIpv4Option at h1
          cases he : ipv4OptionErrors pos r with
          | nil => rw [he] at h1; injection h1 with ho; exact ⟨rfl, ho.symm⟩
          | cons e es => rw [he] at h1; cases h1
        have hhd := decodeIpv4Option_incompleteRoute pos r
          (fun t len d hr => htlv pos t len d (by rw [← hr]; exact List.mem_cons_self)) hok.1
        rw [← hok.2] at hhd
        simp only [List.any_cons, hhd]
        congr 1
        exact ih rest h2 (fun p t len d hm => htlv p t len d (List.mem_cons_of_mem _ hm))

private theorem ipv4OptionErrors_ts_false (pos : Nat) (r : RawOption)
    (h : ipv4OptionErrors pos r false true = []) :
    ipv4OptionErrors pos r false false = [] := by
  unfold ipv4OptionErrors at h ⊢
  cases r with
  | single _ => rfl
  | tlv t len d =>
    dsimp only at h ⊢
    split_ifs at h ⊢
    all_goals simp_all

private theorem interpretAll_ts_false (items : List (Nat × RawOption))
    (os : List (Nat × Ipv4Option)) (h : interpretAll items false true = .ok os) :
    interpretAll items false false = .ok os := by
  induction items generalizing os with
  | nil => exact h
  | cons hd tl ih =>
    rcases hd with ⟨pos, r⟩
    unfold interpretAll at h ⊢
    simp only [Bind.bind, Except.bind] at h ⊢
    cases h1 : interpretIpv4Option pos r false true with
    | error e => rw [h1] at h; cases h
    | ok o =>
      rw [h1] at h
      have h1' : interpretIpv4Option pos r false false = .ok o := by
        unfold interpretIpv4Option at h1 ⊢
        cases he : ipv4OptionErrors pos r false true with
        | cons _ _ => rw [he] at h1; cases h1
        | nil =>
          rw [he] at h1
          rw [ipv4OptionErrors_ts_false pos r he]
          exact h1
      rw [h1']
      cases h2 : interpretAll tl false true with
      | error e => rw [h2] at h; cases h
      | ok rest =>
        rw [h2] at h
        rw [ih rest h2]
        exact h

private theorem ipv4Meaning_sending_eq_recv_no_opts (b : Bytes) (hhl : v4HeaderLen b = 20) :
    ipv4Meaning b true true = ipv4Meaning b false true := by
  unfold ipv4Meaning
  rw [hhl]
  have hf : (frameIpv4Options 20 (slice b 20 (20 - 20))).items = [] := by
    simp only [Nat.sub_self, slice, List.take_zero]
    rw [frameIpv4Options]
  simp only [hf, interpretAll]

private theorem options_fault_none_iff (w : List UInt8) (hw : WellFormed4 w) :
    Clean4 w ↔
      (frameIpv4Options 20 (slice w 20 (v4HeaderLen w - 20))).error = none ∧
      ∀ pos o, (pos, o) ∈ (frameIpv4Options 20 (slice w 20 (v4HeaderLen w - 20))).items →
        ipv4OptionErrors pos o = [] ∧ Ipv4Options.openRoute o = false := by
  have harea : (header4 w).drop 20 = slice w 20 (v4HeaderLen w - 20) := by
    unfold header4 v4HeaderLen slice
    rw [List.drop_take]
  unfold Clean4 optionsFault4 routeOpen4
  rw [harea, optionFault_none_iff]
  set f := frameIpv4Options 20 (slice w 20 (v4HeaderLen w - 20))
  have htlv : ∀ pos t len d, (pos, RawOption.tlv t len d) ∈ f.items → len ≥ 2 ∧ d.length = len - 2 :=
    fun pos t len d hm => frameIpv4Options_tlv_len_aux _ _ (le_refl _) 20 pos t len d hm
  constructor
  · rintro ⟨⟨herr, os, hos⟩, hro⟩
    have hro' : os.any (fun o => o.2.incompleteRoute) = false := by
      simp only [hos] at hro; exact hro
    rw [interpretAll_any_incompleteRoute f.items os hos htlv] at hro'
    have herrs := (Ipv4Decode.interpret_iff f.items).mp ⟨os, hos⟩
    refine ⟨herr, fun pos o hmem => ⟨herrs pos o hmem, ?_⟩⟩
    rw [List.any_eq_false] at hro'
    exact Bool.eq_false_iff.mpr (fun ht => hro' (pos, o) hmem ht)
  · rintro ⟨herr, hall⟩
    obtain ⟨os, hos⟩ := (Ipv4Decode.interpret_iff f.items).mpr (fun pos o hmem => (hall pos o hmem).1)
    refine ⟨⟨herr, os, hos⟩, ?_⟩
    simp only [hos]
    rw [interpretAll_any_incompleteRoute f.items os hos htlv, List.any_eq_false]
    rintro ⟨pos, o⟩ hmem ht
    have := (hall pos o hmem).2
    rw [this] at ht; cases ht

private theorem options_ok_deliver_spec (p : Slice U8) (hl : Usize)
    (h20 : 20 ≤ hl.val) (h60 : hl.val ≤ 60) (hpl : hl.val ≤ p.length) :
    fictionet_proto_ip.ipv4.options_ok p hl .Deliver ⦃ b =>
      b = true ↔
        (frameIpv4Options 20 (slice (wire p.val) 20 (hl.val - 20))).error = none ∧
        ∀ pos o, (pos, o) ∈ (frameIpv4Options 20 (slice (wire p.val) 20 (hl.val - 20))).items →
          ipv4OptionErrors pos o = [] ∧ Ipv4Options.openRoute o = false ⦄ := by
  unfold fictionet_proto_ip.ipv4.options_ok
  split
  · rename_i hle
    have e : hl.val = 20 := by
      have : hl.val ≤ 20 := by
        have := hle; simp [fictionet_proto_ip.ipv4.HEADER_MIN] at this; scalar_tac
      omega
    simp only [WP.spec_ok, e, Nat.sub_self, slice, List.take_zero, true_iff]
    exact ⟨by simp [frameIpv4Options], fun _ _ h => by simp [frameIpv4Options] at h⟩
  · unfold fictionet_proto_ip.ipv4.options_checked
    step as ⟨s, back, hs, hslen, hback⟩
    step as ⟨src, hsrc, hsrclen⟩
    step as ⟨s2, hs2⟩
    have hheld : (back s2).val.take hl.val = p.val.take hl.val := by
      have hlen : src.val.length = hl.val := by simpa [Slice.length] using hsrclen
      rw [hback, hs2, hsrc]
      have e : (p.val.slice 0 hl.val) = p.val.take hl.val := by simp [List.slice]
      rw [e]
      have := Ipv4Decode.take_setSlice (Std.Array.repeat 60#usize 0#u8).val (p.val.take hl.val)
        (by simp; omega)
      simpa [show (p.val.take hl.val).length = hl.val by simp; omega] using this
    have harea : (Ipv4Options.hb (back s2) hl.val).drop 20 = slice (wire p.val) 20 (hl.val - 20) := by
      have := Ipv4Decode.area_eq p.val hl.val (back s2) hheld
      simpa [wire] using this
    have hc := Ipv4Options.contents_deliver (back s2) hl h20 h60
    rw [harea] at hc
    apply WP.spec_bind hc
    intro r ⟨hr, hiff⟩
    rcases hr with rfl | rfl
    · simp only [WP.spec_ok, true_iff]
      exact hiff.mp rfl
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro h; have := hiff.mpr h; cases this

/-- `v4.taken p` accepts iff `WellFormed4 (wire p.val) ∧ Clean4 (wire p.val)`,
returning every decoded IPv4 header field and `V4HeaderTrusted`. -/
theorem taken_spec (p : Slice U8) :
    v4.taken p ⦃ r =>
      match r with
      | none => ¬ (WellFormed4 (wire p.val) ∧ Clean4 (wire p.val))
      | some h =>
          WellFormed4 (wire p.val) ∧ Clean4 (wire p.val) ∧
          V4HeaderTrusted (wire p.val) ∧
          (∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val)) ∧
          h.header_len.val = v4HeaderLen (wire p.val) ∧
          h.total_len.val = v4TotalLength (wire p.val) ∧
          h.tos.val = v4Tos (wire p.val) ∧
          h.identification.val = v4Identification (wire p.val) ∧
          h.dont_fragment = v4DF (wire p.val) ∧
          h.more_fragments = v4MF (wire p.val) ∧
          h.fragment_offset.val = v4FragmentOffset (wire p.val) ∧
          h.ttl.val = v4Ttl (wire p.val) ∧
          h.protocol.val = v4Protocol (wire p.val) ∧
          h.source.val = v4Src (wire p.val) ∧
          h.destination.val = v4Dst (wire p.val) ⦄ := by
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  have hmin : fictionet_proto_ip.ipv4.HEADER_MIN = 20#usize := by
    unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  unfold v4.taken
  have hdec_step :
      fictionet_proto_ip.ipv4.decode p fictionet_proto_ip.ip.Direction.Deliver =
      (if Slice.len p < 20#usize then ok (.Err .Truncated)
       else do
         let w0 ← fictionet_proto_ip.ipv4.be32 p 0#usize
         let i1 ← w0 >>> 24#i32
         let first ← lift (UScalar.cast .U8 i1)
         if first != 69#u8 then fictionet_proto_ip.ipv4.decode_other p first .Deliver
         else fictionet_proto_ip.ipv4.decode p .Receive) := by
    by_cases h20' : Slice.len p < 20#usize
    · unfold fictionet_proto_ip.ipv4.decode; rw [hmin]; simp only [h20', ↓reduceIte]
    · have hp20' : 20 ≤ p.length := by scalar_tac
      obtain ⟨w0, hw0, _⟩ := ok_of_spec (Ipv4Decode.be32_spec p 0#usize (by scalar_tac))
      obtain ⟨i1, hi1, _⟩ := ok_of_spec (show w0 >>> 24#i32 ⦃ r => r.val = w0.val >>> 24 ⦄ by
        step as ⟨r, hr, _⟩; exact hr)
      have hlhs : fictionet_proto_ip.ipv4.decode p .Deliver =
          (if ((UScalar.cast .U8 i1 : U8) != 69#u8) = true
           then fictionet_proto_ip.ipv4.decode_other p (UScalar.cast .U8 i1) .Deliver
           else fictionet_proto_ip.ipv4.decode p .Receive) := by
        by_cases h69 : ((UScalar.cast .U8 i1 : U8) != 69#u8) = true
        · unfold fictionet_proto_ip.ipv4.decode; rw [hmin]
          simp only [h20', ↓reduceIte, hw0, hi1, lift, bind_ok, h69]
        · conv_lhs => unfold fictionet_proto_ip.ipv4.decode
          conv_rhs => rw [ite_eq_right_iff.mpr (fun h => absurd h h69)]; unfold fictionet_proto_ip.ipv4.decode
          rw [hmin]
          simp only [h20', ↓reduceIte, hw0, hi1, lift, bind_ok, h69, Bool.false_eq_true]
      have hrhs : (if Slice.len p < 20#usize then ok (.Err .Truncated)
           else do
             let w0 ← fictionet_proto_ip.ipv4.be32 p 0#usize
             let i1 ← w0 >>> 24#i32
             let first ← lift (UScalar.cast .U8 i1)
             if first != 69#u8 then fictionet_proto_ip.ipv4.decode_other p first .Deliver
             else fictionet_proto_ip.ipv4.decode p .Receive) =
          (if ((UScalar.cast .U8 i1 : U8) != 69#u8) = true
           then fictionet_proto_ip.ipv4.decode_other p (UScalar.cast .U8 i1) .Deliver
           else fictionet_proto_ip.ipv4.decode p .Receive) := by
        simp only [h20', ↓reduceIte, hw0, hi1, lift, bind_ok, bind_tc_ok]
      exact hlhs.trans hrhs.symm
  rw [hdec_step]
  by_cases h20 : Slice.len p < 20#usize
  · simp only [h20, ↓reduceIte, bind_ok, WP.spec_ok]
    intro ⟨hw, _⟩; have := hw.1; rw [hlen] at this; scalar_tac
  simp only [h20, ↓reduceIte]
  have hp20 : 20 ≤ p.length := by scalar_tac
  obtain ⟨w0, hw0, hw0v⟩ := ok_of_spec (Ipv4Decode.be32_spec p 0#usize (by scalar_tac))
  change w0.val = be32 (wire p.val) 0 at hw0v
  rw [hw0, bind_ok]
  step as ⟨sh, hsh, _⟩
  simp only [lift, bind_ok]
  set b0 : U8 := UScalar.cast .U8 sh
  have hb0v : b0.val = byteAt (wire p.val) 0 := by
    have hshv : sh.val = be32 (wire p.val) 0 / 2 ^ 24 := by
      rw [hsh, hw0v, Nat.shiftRight_eq_div_pow]
    have hdiv : be32 (wire p.val) 0 / 2 ^ 24 = byteAt (wire p.val) 0 := by
      unfold be32 beNat
      rw [show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      have hb0 := Ipv6Write.byteAt_lt (wire p.val) 0
      have hb1 := Ipv6Write.byteAt_lt (wire p.val) 1
      have hb2 := Ipv6Write.byteAt_lt (wire p.val) 2
      have hb3 := Ipv6Write.byteAt_lt (wire p.val) 3
      omega
    have hlt256 : byteAt (wire p.val) 0 < 256 := Ipv6Write.byteAt_lt (wire p.val) 0
    rw [show b0.val = sh.val % 2 ^ UScalarTy.U8.numBits from UScalar.cast_val_eq .U8 sh,
      hshv, hdiv]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt256)
  by_cases h69 : b0 != 69#u8
  · simp only [h69, ↓reduceIte]
    unfold fictionet_proto_ip.ipv4.decode_other
    rw [hmin]
    step as ⟨ver, hver, _⟩
    have hverv : ver.val = byteAt (wire p.val) 0 / 16 := by
      rw [hver, hb0v, Nat.shiftRight_eq_div_pow]
    by_cases hv4 : ver != 4#u8
    · simp only [hv4, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have h4 : ver = 4#u8 := UScalar.eq_of_val_eq (by rw [hverv, hw.2.1]; rfl)
      simp [h4] at hv4
    simp only [hv4, Bool.false_eq_true, ↓reduceIte]
    have hv4eq : byteAt (wire p.val) 0 / 16 = 4 := by
      have hveq : ver = 4#u8 := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hv4)
      rw [← hverv, hveq]; rfl
    simp only [lift, bind_ok]
    have hlow_lt : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 16 := by
      rw [U8.cast_Usize_val_eq, UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    obtain ⟨hl, hhl_op, hhl⟩ := ok_of_spec (show (UScalar.cast .Usize (b0 &&& 15#u8) : Usize) * 4#usize ⦃ x =>
        x.val = (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val * 4 ⦄ by
      step as ⟨x, hx⟩; exact hx)
    rw [hhl_op, bind_ok]
    have hihl : v4Ihl (wire p.val) = b0.val % 16 := by unfold v4Ihl; rw [hb0v]
    have hhlv : hl.val = v4HeaderLen (wire p.val) := by
      rw [hhl, U8.cast_Usize_val_eq, UScalar.val_and, v4HeaderLen, hihl]
      rw [show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hhl60 : hl.val ≤ 60 := by
      rw [hhlv]; unfold v4HeaderLen v4Ihl; omega
    by_cases hbad_ihl : hl < 20#usize
    · simp only [hbad_ihl, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩; have := hw.2.2.1; unfold v4HeaderLen at hhlv; scalar_tac
    simp only [hbad_ihl, ↓reduceIte]
    have hhl20 : 20 ≤ hl.val := by scalar_tac
    have hihl5 : 5 ≤ v4Ihl (wire p.val) := by unfold v4HeaderLen at hhlv; omega
    by_cases htrunc_hl : Slice.len p < hl
    · simp only [htrunc_hl, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have := hw.2.2.2.1; have := hw.2.2.2.2.1
      rw [hlen] at this; unfold v4HeaderLen at hhlv; scalar_tac
    simp only [htrunc_hl, ↓reduceIte]
    have hpl_hl : hl.val ≤ p.length := by scalar_tac
    step as ⟨hdr, hhdr⟩
    have hhdrlen : hdr.length = hl.val := by
      simp [Slice.length, hhdr, List.slice, show hl.val ≤ p.val.length from by simpa [Slice.length] using hpl_hl]
    have hhdr_w : wire hdr.val = header4 (wire p.val) := by
      rw [hhdr, wire_eq]
      unfold header4
      simp only [List.slice, slice, wire, List.drop_zero, List.map_take, hhlv, v4HeaderLen, Nat.sub_zero]
    obtain ⟨ck, hck, hck_spec⟩ := ok_of_spec (IpCodecWire.checksum_verifies hdr)
    rw [hck, bind_ok]
    by_cases hbad_ck : ck != 0#u16
    · simp only [hbad_ck, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have hck0 : ck = 0#u16 := UScalar.eq_of_val_eq (by
        have := hck_spec.mpr (by change ChecksumVerifies (wire hdr.val); rw [hhdr_w]; exact hw.2.2.2.2.2)
        rw [this]; rfl)
      simp [hck0] at hbad_ck
    simp only [hbad_ck, Bool.false_eq_true, ↓reduceIte]
    have hck_ok : ChecksumVerifies (header4 (wire p.val)) := by
      have hck0 : ck.val = 0 := by simpa using hbad_ck
      rw [← hhdr_w]; exact hck_spec.mp hck0
    obtain ⟨tl16, htl16, htl16v⟩ := ok_of_spec (Ipv4Decode.be16_spec p 2#usize (by scalar_tac))
    rw [htl16, bind_ok]
    set tl : Usize := UScalar.cast .Usize tl16
    have htlv : tl.val = v4TotalLength (wire p.val) := by
      have htl_eq : tl.val = tl16.val := by dsimp only [tl]; scalar_tac
      rw [htl_eq]; simpa [v4TotalLength, wire] using htl16v
    by_cases hbad_tl : tl < hl
    · simp only [hbad_tl, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have := hw.2.2.2.1; unfold v4HeaderLen at hhlv; scalar_tac
    simp only [hbad_tl, ↓reduceIte]
    have hhl_le_tl : v4Ihl (wire p.val) * 4 ≤ v4TotalLength (wire p.val) := by
      unfold v4HeaderLen at hhlv; scalar_tac
    by_cases htrunc_tl : Slice.len p < tl
    · simp only [htrunc_tl, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have := hw.2.2.2.2.1; rw [hlen] at this; scalar_tac
    simp only [htrunc_tl, ↓reduceIte]
    have htl_le_p : v4TotalLength (wire p.val) ≤ (wire p.val).length := by
      rw [hlen]; scalar_tac
    have hwf : WellFormed4 (wire p.val) :=
      ⟨by rw [hlen]; exact hp20, hv4eq, hihl5, hhl_le_tl, htl_le_p, hck_ok⟩
    obtain ⟨optok, hoptok, hopt_iff⟩ := ok_of_spec (options_ok_deliver_spec p hl hhl20 hhl60 hpl_hl)
    rw [hoptok, bind_ok]
    rw [hhlv] at hopt_iff
    by_cases hopt : optok = true
    · simp only [hopt, ↓reduceIte]
      have hclean : Clean4 (wire p.val) := (options_fault_none_iff (wire p.val) hwf).mpr (hopt_iff.mp hopt)
      obtain ⟨h, hh, hf1, hf2, hf⟩ := ok_of_spec (Ipv4Decode.fields_spec p hl tl hp20)
      rw [hh, bind_ok, bind_ok, WP.spec_ok]
      have htrust : V4HeaderTrusted (wire p.val) := ⟨hwf.1, hwf.2.1, hwf.2.2.1, by rw [← hhlv]; omega, hck_ok⟩
      have hmean : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val) := by
        obtain ⟨herr, hall⟩ := hopt_iff.mp hopt
        have hhi : ∃ os, interpretAll (frameIpv4Options 20 (slice (wire p.val) 20 (v4HeaderLen (wire p.val) - 20))).items = .ok os := by
          exact (Ipv4Decode.interpret_iff _).mpr (fun pos o hmem => (hall pos o hmem).1)
        obtain ⟨os, hos⟩ := hhi
        unfold ipv4Meaning
        have hcond : (wire p.val).length ≥ 20 ∧ v4Ihl (wire p.val) ≥ 5 ∧
            v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) ∧
            v4TotalLength (wire p.val) ≤ (wire p.val).length ∧
            (frameIpv4Options 20 (slice (wire p.val) 20 (v4HeaderLen (wire p.val) - 20))).error = none :=
          ⟨hwf.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, herr⟩
        simp only [hcond, and_self, ↓reduceIte, hos]
        refine ⟨_, rfl, ?_⟩
        rfl
      obtain ⟨f1, f2, _, f4, f5, f6, f7, f8, _, f10, f11⟩ := hf
      refine ⟨hwf, hclean, htrust, hmean, ?_, ?_, f1, f2, f4, f5, f6, f7, f8, f10, f11⟩
      · rw [hf1, hhlv]
      · rw [hf2, htlv]
    · simp only [hopt, Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨_, hclean⟩
      exact hopt (hopt_iff.mpr ((options_fault_none_iff (wire p.val) hwf).mp hclean))
  · simp only [h69, Bool.false_eq_true, ↓reduceIte]
    have hb0_69 : byteAt (wire p.val) 0 = 69 := by
      have heq : b0 = 69#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h69)
      rw [← hb0v, heq]; rfl
    have hihl_5 : v4Ihl (wire p.val) = 5 := by unfold v4Ihl; rw [hb0_69]
    have hhl_20 : v4HeaderLen (wire p.val) = 20 := by unfold v4HeaderLen; rw [hihl_5]
    have hframe_empty : frameIpv4Options 20 (slice (wire p.val) 20 (v4HeaderLen (wire p.val) - 20)) =
        { items := [], error := none, padStart := 20, padding := [] } := by
      rw [hhl_20]; simp [slice, frameIpv4Options]
    obtain ⟨r, hr, hspec⟩ := ok_of_spec (Ipv4Decode.ipv4_header_decode p)
    rw [hr, bind_ok]
    cases r with
    | Ok h =>
      simp only [WP.spec_ok]
      obtain ⟨_, htrust, hhl_tl, htl_len, ⟨d, hmd, hdp⟩, fhl, ftl, f1, f2, _, f4, f5, f6, f7, f8, _, f10, f11⟩ := hspec
      have hwf : WellFormed4 (wire p.val) :=
        ⟨htrust.1, htrust.2.1, htrust.2.2.1, hhl_tl, htl_len, htrust.2.2.2.2⟩
      have hclean : Clean4 (wire p.val) :=
        (options_fault_none_iff (wire p.val) hwf).mpr ⟨by rw [hframe_empty], fun _ _ hm => by rw [hframe_empty] at hm; cases hm⟩
      have hdp' : d.payload = payload4 (wire p.val) := by
        rw [hdp, fhl, ftl]; rfl
      exact ⟨hwf, hclean, htrust, ⟨d, hmd, hdp'⟩, fhl, ftl, f1, f2, f4, f5, f6, f7, f8, f10, f11⟩
    | Err e =>
      simp only [WP.spec_ok]
      intro ⟨hwf, _⟩
      obtain ⟨_, herr⟩ := hspec
      cases e with
      | Truncated =>
        change Ipv4HasError (wire p.val) .truncated at herr
        unfold Ipv4HasError at herr
        rcases herr with h1 | ⟨_, h2⟩ | ⟨_, h3⟩
        · have := hwf.1; omega
        · have := hwf.2.2.2.1; have := hwf.2.2.2.2.1; unfold v4HeaderLen at *; omega
        · have := hwf.2.2.2.2.1; omega
      | BadVersion =>
        change Ipv4HasError (wire p.val) .badVersion at herr
        exact herr.2 hwf.2.1
      | BadIhl =>
        change Ipv4HasError (wire p.val) .badIhl at herr
        have := herr.2; have := hwf.2.2.1; omega
      | BadChecksum =>
        change Ipv4HasError (wire p.val) .badChecksum at herr
        have hck_w : ChecksumVerifies ((wire p.val).take (v4HeaderLen (wire p.val))) := hwf.2.2.2.2.2
        exact herr.2.2.2 hck_w
      | BadTotalLength =>
        change Ipv4HasError (wire p.val) .badTotalLength at herr
        have := herr.2; have := hwf.2.2.2.1; unfold v4HeaderLen at *; omega
      | Option =>
        obtain ⟨q, hq⟩ := herr
        rcases hq with h | h | h | h | h <;>
          (change Ipv4HasError (wire p.val) _ at h; dsimp only [Ipv4HasError, Ipv4OptionsError] at h; rw [hframe_empty] at h; simp at h)

/-! ## `v4.Host.addressed4` against `Addressed4 (hostOf c e4 e6)` -/

/-- The source is bad for IPv4 arrival against `e4`. -/
def SrcBad4 (e4 : List Cidr4) (s d : U32) : Prop :=
  14 ≤ s.val / 268435456 ∨ s.val / 16777216 = 127 ∨ d.val / 16777216 = 127 ∨
    ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val

/-- The destination is one of `e4`'s addresses. -/
def IsLocal4 (e4 : List Cidr4) (d : U32) : Prop :=
  ∃ e ∈ e4, e.address.val = d.val

/-- The destination is a broadcast `e4` takes. -/
def IsBcast4 (e4 : List Cidr4) (d : U32) : Prop :=
  d.val = 4294967295 ∨ d.val = 0 ∨ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = d.val

private theorem broadcast_of_spec (e : Cidr4) :
    v4.broadcast_of e ⦃ o =>
      match o with
      | none => ¬ e.«prefix».val < 31
      | some b => e.«prefix».val < 31 ∧ b.bv = directed e ⦄ := by
  unfold v4.broadcast_of
  by_cases h31 : e.«prefix» >= 31#u8
  · simp only [h31, ↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [h31, ↓reduceIte]
    have hlt : e.«prefix».val < 31 := by scalar_tac
    obtain ⟨m, hm, hmbv⟩ := ok_of_spec (mask4_spec e.«prefix»)
    rw [hm, bind_ok, lift, bind_ok, lift, bind_ok, lift, bind_ok, WP.spec_ok]
    refine ⟨hlt, ?_⟩
    unfold directed RfcFormIpReading.ipDirected
    simp only [UScalar.bv_or, UScalar.bv_and, UScalar.bv_not, hmbv]

private def classify4F (cast : v4.Cast4) (e : Cidr4) (d : U32) : v4.Cast4 :=
  match cast with
  | .Not =>
      if e.address = d then .Ours
      else if e.«prefix».val < 31 ∧ directed e = d.bv then .Broadcast
      else .Not
  | c => c

private theorem classify4_spec (cast : v4.Cast4) (e : Cidr4) (d : U32) :
    v4.classify4 cast e d ⦃ r => r = classify4F cast e d ⦄ := by
  unfold v4.classify4
  cases cast with
  | Ours | Broadcast | Multicast => simp [classify4F]
  | Not =>
    simp only [bind_ok, ↓reduceIte]
    by_cases ha : e.address = d
    · simp [ha, classify4F]
    · simp only [ha, ↓reduceIte]
      obtain ⟨o, ho, hov⟩ := ok_of_spec (broadcast_of_spec e)
      rw [ho, bind_ok]
      cases o with
      | none => simp [classify4F, ha, hov]
      | some b =>
        obtain ⟨hlt, hbv⟩ := hov
        by_cases hbd : b = d
        · have hd : directed e = d.bv := by rw [← hbv, hbd]
          simp [classify4F, ha, hlt, hd, hbd]
        · have hd : directed e ≠ d.bv := fun h => hbd (UScalar.eq_of_val_eq (by show b.bv.toNat = d.bv.toNat; rw [hbv, h]))
          simp [classify4F, ha, hlt, hd, hbd]

def IsGroup4 (g4 : List U32) (d : U32) : Prop :=
  d.val = 3758096385 ∨ d ∈ g4

private def final4F (g4 : List U32) (d : U32) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) : v4.Cast4 :=
  match cast, link with
  | .Ours, .Broadcast => .Not
  | .Not, _ => if d.val / 268435456 = 14 ∧ d ∈ g4 then .Multicast else .Not
  | c, _ => c

private theorem directed_not_mcast (e : Cidr4) (h224 : e.address.val / 16777216 < 224)
    (hp : e.«prefix».val < 31) : (directed e).toNat / 268435456 ≠ 14 := by
  intro h14
  by_cases hp4 : e.«prefix».val < 4
  · -- Bit 28 of `maskOf prefix` is 0, so bit 28 of `directed e` is 1, making `/ 2^28` odd!
    have hbit28 : (directed e)[28] = true := by
      unfold directed RfcFormIpReading.ipDirected
      simp only [BitVec.getElem_or, BitVec.getElem_not]
      have hm28 : (maskOf e.«prefix».val)[28] = false := by
        unfold maskOf RfcFormIpReading.ipMask4
        by_cases hp0 : e.«prefix».val = 0
        · simp [hp0]
        · have hlt32 : ¬ e.«prefix».val ≥ 32 := by omega
          simp only [hp0, hlt32, ↓reduceIte, BitVec.getElem_shiftLeft]
          have : (28 : Nat) < 32 - e.«prefix».val := by omega
          simp [this]
      simp [hm28]
    have htb : (directed e).toNat.testBit 28 = true := by
      rw [← BitVec.getElem_eq_testBit_toNat _ 28 (by omega)]; exact hbit28
    rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 28 : Nat) = 268435456 from rfl, h14] at htb
    cases htb
  · -- `prefix ≥ 4`: top 4 bits of `maskOf prefix` are all 1, so top 4 bits of `directed e` = top 4 bits of `e.address` < 14!
    have hm_hi : (maskOf e.«prefix».val).toNat / 268435456 = 15 := by
      unfold maskOf RfcFormIpReading.ipMask4
      have hne0 : e.«prefix».val ≠ 0 := by omega
      have hlt32 : ¬ e.«prefix».val ≥ 32 := by omega
      simp only [hne0, hlt32, ↓reduceIte]
      have hshift : (32 - e.«prefix».val) ≤ 28 := by omega
      have hval : (BitVec.allOnes 32 <<< (32 - e.«prefix».val)).toNat =
          (4294967295 * 2 ^ (32 - e.«prefix».val)) % 2 ^ 32 := by
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [hval]
      have hpow : 2 ^ (32 - e.«prefix».val) ∣ 268435456 := by
        refine ⟨2 ^ (28 - (32 - e.«prefix».val)), ?_⟩
        rw [← Nat.pow_add, show (32 - e.«prefix».val) + (28 - (32 - e.«prefix».val)) = 28 by omega]
      have htop : ∀ k ≤ 28, (4294967295 * 2 ^ k) % 4294967296 / 268435456 = 15 := by
        intro k hk
        have hlt : 2 ^ k ≤ 268435456 := Nat.pow_le_pow_right (by omega) hk
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        have hmod : (4294967295 * 2 ^ k) % 4294967296 = 4294967296 - 2 ^ k := by
          have : 4294967295 * 2 ^ k = (2 ^ k - 1) * 4294967296 + (4294967296 - 2 ^ k) := by
            have := Nat.mul_sub_right_distrib (2 ^ k) 1 4294967296; omega
          rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      exact htop (32 - e.«prefix».val) hshift
    have hnot_lo : (~~~ maskOf e.«prefix».val).toNat < 268435456 := by
      have h1 : (~~~ maskOf e.«prefix».val).toNat = 2 ^ 32 - 1 - (maskOf e.«prefix».val).toNat := BitVec.toNat_not
      have h2 := (maskOf e.«prefix».val).isLt
      omega
    have hand_le : (e.address.bv &&& maskOf e.«prefix».val).toNat ≤ e.address.val := by
      rw [BitVec.toNat_and]; exact Nat.and_le_left
    have hor_le : (directed e).toNat ≤
        (e.address.bv &&& maskOf e.«prefix».val).toNat + (~~~ maskOf e.«prefix».val).toNat := by
      unfold directed RfcFormIpReading.ipDirected
      rw [BitVec.toNat_or]
      exact Nat.or_le_add
    have : e.address.val < 14 * 268435456 := by omega
    have h13 : (e.address.bv &&& maskOf e.«prefix».val).toNat / 268435456 ≤ 13 := by omega
    have hdisj : (e.address.bv &&& maskOf e.«prefix».val).toNat / 268435456 * 268435456 + 268435456 ≤ 14 * 268435456 := by omega
    have hdir_top : (directed e).toNat / 268435456 = (e.address.bv &&& maskOf e.«prefix».val).toNat / 268435456 := by
      unfold directed RfcFormIpReading.ipDirected
      have hb : ∀ i, 28 ≤ i → i < 32 →
          (e.address.bv &&& maskOf e.«prefix».val ||| ~~~ maskOf e.«prefix».val).toNat.testBit i =
          (e.address.bv &&& maskOf e.«prefix».val).toNat.testBit i := by
        intro i hi1 hi2
        rw [BitVec.toNat_or, Nat.testBit_or]
        have hnot_lo' : (~~~ maskOf e.«prefix».val).toNat < 2 ^ 28 := hnot_lo
        have h0 : (~~~ maskOf e.«prefix».val).toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hnot_lo' (Nat.pow_le_pow_right (by omega) hi1))
        simp only [h0, Bool.or_false]
      have heq_div : ∀ a b : Nat, a < 2 ^ 32 → b < 2 ^ 32 →
          (∀ i, 28 ≤ i → i < 32 → a.testBit i = b.testBit i) → a / 268435456 = b / 268435456 := by
        intro a b ha hb hbits
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj : j < 4
        · rw [show (268435456 : Nat) = 2 ^ 28 from rfl, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
          rw [Nat.add_comm]; exact hbits (28 + j) (by omega) (by omega)
        · have h1 : a / 268435456 < 2 ^ j := lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ j))
          have h2 : b / 268435456 < 2 ^ j := lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ j))
          rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
      exact heq_div _ _ (BitVec.isLt _) (BitVec.isLt _) hb
    omega

private theorem addressed4_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (g4 : List U32)
    (hany : host.config.any_ip = false)
    (hg4le : host.groups4_len.val ≤ 8)
    (hg4eq : host.groups4.val.take host.groups4_len.val = g4)
    (s d : U32) (link : fictionet_interface_packets.LinkCast)
    (a : Slice Cidr4) (hle : host.v4_len.val ≤ a.length) :
    ∀ (n : Nat) (at' : Usize) (cast : v4.Cast4), host.v4_len.val - at'.val ≤ n →
      v4.Host.addressed4_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.identification host.limit host.limit4 host.icmp host.payload_max
        host.routes4_len host.routes6_len host.now host.last4_until host.last6_until
        host.routes4 host.routes6 host.want_wake host.redirect4_src host.redirect4_dst
        host.redirect4_tos host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
        host.groups4 host.groups6 s d link cast a at' ⦃ r =>
        r =
          if ∃ e ∈ (a.val.take host.v4_len.val).drop at'.val, e.«prefix».val < 31 ∧ directed e = s.bv then .Not
          else final4F g4 d (((a.val.take host.v4_len.val).drop at'.val).foldl (fun c e => classify4F c e d) cast) link ⦄ := by
  have hbase : ∀ (cast : v4.Cast4),
      (do
        let b2 ← match cast with | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false | .Not => ok false
        if b2 then
          let b3 ← match link with | .Unicast => ok false | .Multicast => ok false | .Broadcast => ok true
          if b3 then ok v4.Cast4.Not else ok v4.Cast4.Ours
        else
          let b3 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true
          if b3 then
            let i15 ← d >>> 28#i32
            if i15 = 14#u32 then
              let b4 ← Host.has_group4 mem host d
              if b4 then ok v4.Cast4.Multicast
              else
                let b5 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true
                if b5 then
                  if host.config.any_ip then
                    let b6 ← match link with | .Unicast => ok false | .Multicast => ok false | .Broadcast => ok true
                    if b6 then ok cast
                    else do
                      let b7 ← v4.Host.any_ip_ours4 mem host d
                      if b7 then ok v4.Cast4.Ours else ok cast
                  else ok cast
                else ok cast
            else
              let b5 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true
              if b5 then
                if host.config.any_ip then
                  let b6 ← match link with | .Unicast => ok false | .Multicast => ok false | .Broadcast => ok true
                  if b6 then ok cast
                  else do
                    let b7 ← v4.Host.any_ip_ours4 mem host d
                    if b7 then ok v4.Cast4.Ours else ok cast
                else ok cast
              else ok cast
          else
            let b5 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true
            if b5 then
              if host.config.any_ip then
                let b6 ← match link with | .Unicast => ok false | .Multicast => ok false | .Broadcast => ok true
                if b6 then ok cast
                else do
                  let b7 ← v4.Host.any_ip_ours4 mem host d
                  if b7 then ok v4.Cast4.Ours else ok cast
              else ok cast
            else ok cast) ⦃ r => r = final4F g4 d cast link ⦄ := by
    intro cast
    cases cast with
    | Ours => cases link <;> simp [final4F, WP.spec_ok]
    | Broadcast => simp [final4F, WP.spec_ok]
    | Multicast => simp [final4F, WP.spec_ok]
    | Not =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i15, hi15, _⟩
      have hi15v : i15.val = d.val / 268435456 := by rw [hi15, Nat.shiftRight_eq_div_pow]
      by_cases h14 : i15 = 14#u32
      · have hd14 : d.val / 268435456 = 14 := by rw [← hi15v, h14]; rfl
        simp only [h14, ↓reduceIte]
        step with host_has_group4_spec mem host d hg4le as ⟨b4, hb4⟩
        rw [hg4eq] at hb4
        have hb4_iff : b4 = true ↔ d ∈ g4 := by
          rw [hb4, List.any_eq_true]; simp [eq_comm]
        by_cases hmem : d ∈ g4
        · have hb4t : b4 = true := hb4_iff.mpr hmem
          simp [hb4t, final4F, hd14, hmem, WP.spec_ok]
        · have hb4f : b4 = false := Bool.eq_false_iff.mpr (mt hb4_iff.mp hmem)
          simp [hb4f, hany, final4F, hd14, hmem, WP.spec_ok]
      · have hnd14 : d.val / 268435456 ≠ 14 := fun h => h14 (UScalar.eq_of_val_eq (by rw [hi15v, h]; rfl))
        simp [h14, hany, final4F, hnd14, WP.spec_ok]
  have hhost_eta : Host.mk host.config host.v4 host.v4_len host.v6 host.v6_len host.last4 host.last6
      host.identification host.limit host.limit4 host.icmp host.payload_max host.routes4_len
      host.routes6_len host.now host.last4_until host.last6_until host.routes4 host.routes6
      host.want_wake host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set
      host.redirect4_gw host.groups4_len host.groups6_len host.groups4 host.groups6 = host := by
    cases host; rfl
  intro n
  induction n with
  | zero =>
    intro at' cast hn
    rw [v4.Host.addressed4_loop.eq_def]
    have hge : ¬ at' < host.v4_len := by scalar_tac
    have hnil : (a.val.take host.v4_len.val).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    simp only [hge, ↓reduceIte, hnil, List.not_mem_nil, false_and, exists_false, List.foldl_nil, hhost_eta]
    exact hbase cast
  | succ n ih =>
    intro at' cast hn
    rw [v4.Host.addressed4_loop.eq_def]
    by_cases hlt : at' < host.v4_len
    · simp only [hlt, ↓reduceIte]
      have hat_lt : at'.val < host.v4_len.val := by scalar_tac
      have hdrop : (a.val.take host.v4_len.val).drop at'.val =
          a.val[at'.val]'(by have := hle; simp [Slice.length] at this; omega) ::
          (a.val.take host.v4_len.val).drop (at'.val + 1) := by
        have hlt_t : at'.val < (a.val.take host.v4_len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hle; omega
        rw [List.drop_eq_getElem_cons hlt_t, List.getElem_take]
      step as ⟨e, he⟩
      have he_eq : e = a.val[at'.val]'(by have := hle; simp [Slice.length] at this; omega) := by
        simpa [getElem!_pos, Slice.length] using he
      obtain ⟨o, ho, hov⟩ := ok_of_spec (broadcast_of_spec e)
      rw [ho, bind_ok]
      cases o with
      | none =>
        obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (classify4_spec cast e d)
        rw [hc1, bind_ok]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 c1 (by scalar_tac))
        intro r hr
        rw [hr, hat1, hc1v, hdrop, ← he_eq]
        simp [hov]
      | some b =>
        obtain ⟨hp31, hbv⟩ := hov
        by_cases hbs : b = s
        · simp only [hbs, ↓reduceIte, WP.spec_ok]
          rw [hdrop, ← he_eq]
          have hdir : directed e = s.bv := by rw [← hbv, hbs]
          have hex : ∃ x ∈ e :: (a.val.take host.v4_len.val).drop (at'.val + 1),
              x.«prefix».val < 31 ∧ directed x = s.bv := ⟨e, List.mem_cons_self, hp31, hdir⟩
          simp only [hex, ↓reduceIte]
        · simp only [hbs, ↓reduceIte]
          have hdir : directed e ≠ s.bv := fun h => hbs (UScalar.eq_of_val_eq (by show b.bv.toNat = s.bv.toNat; rw [hbv, h]))
          obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (classify4_spec cast e d)
          rw [hc1, bind_ok]
          step as ⟨at1, hat1⟩
          apply WP.spec_mono (ih at1 c1 (by scalar_tac))
          intro r hr
          rw [hr, hat1, hc1v, hdrop, ← he_eq]
          have hmem_iff : (∃ x ∈ e :: (a.val.take host.v4_len.val).drop (at'.val + 1),
              x.«prefix».val < 31 ∧ directed x = s.bv) ↔
              (∃ x ∈ (a.val.take host.v4_len.val).drop (at'.val + 1),
              x.«prefix».val < 31 ∧ directed x = s.bv) := by
            simp [hdir]
          simp only [hmem_iff, List.foldl_cons]
    · simp only [hlt, ↓reduceIte]
      have hge : host.v4_len.val ≤ at'.val := by scalar_tac
      have hnil : (a.val.take host.v4_len.val).drop at'.val = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      simp only [hnil, List.not_mem_nil, false_and, exists_false, ↓reduceIte, List.foldl_nil, hhost_eta]
      exact hbase cast

private theorem foldl_classify4_keep (l : List Cidr4) (d : U32) (c : v4.Cast4) (hne : c ≠ .Not) :
    l.foldl (fun acc e => classify4F acc e d) c = c := by
  induction l generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have : classify4F c x d = c := by cases c <;> simp_all [classify4F]
    rw [this]; exact ih c hne

private theorem foldl_classify4_not (l : List Cidr4) (d : U32)
    (H : ∀ e ∈ l, ∀ f ∈ l, f.«prefix».val < 31 → e.address.val ≠ (directed f).toNat) :
    l.foldl (fun acc e => classify4F acc e d) .Not =
      if ∃ e ∈ l, e.address.val = d.val then .Ours
      else if ∃ e ∈ l, e.«prefix».val < 31 ∧ (directed e).toNat = d.val then .Broadcast
      else .Not := by
  induction l with
  | nil => simp
  | cons e t ih =>
    have Ht : ∀ x ∈ t, ∀ y ∈ t, y.«prefix».val < 31 → x.address.val ≠ (directed y).toNat :=
      fun x hx y hy => H x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons]
    by_cases ha : e.address = d
    · have hstep : classify4F .Not e d = .Ours := by simp [classify4F, ha]
      rw [hstep, foldl_classify4_keep t d .Ours (by simp)]
      have hex : ∃ x ∈ e :: t, x.address.val = d.val := ⟨e, List.mem_cons_self, by rw [ha]⟩
      simp only [hex, ↓reduceIte]
    · have hav : e.address.val ≠ d.val := fun h => ha (UScalar.eq_of_val_eq h)
      by_cases hb : e.«prefix».val < 31 ∧ directed e = d.bv
      · have hstep : classify4F .Not e d = .Broadcast := by simp [classify4F, ha, hb]
        rw [hstep, foldl_classify4_keep t d .Broadcast (by simp)]
        have hbv : (directed e).toNat = d.val := by rw [hb.2]; rfl
        have hno : ¬ ∃ x ∈ e :: t, x.address.val = d.val := by
          rintro ⟨x, hx, hxv⟩
          exact H x hx e List.mem_cons_self hb.1 (by rw [hxv, hbv])
        have hyes : ∃ x ∈ e :: t, x.«prefix».val < 31 ∧ (directed x).toNat = d.val :=
          ⟨e, List.mem_cons_self, hb.1, hbv⟩
        simp only [hno, hyes, ↓reduceIte]
      · have hstep : classify4F .Not e d = .Not := by simp [classify4F, ha, hb]
        rw [hstep, ih Ht]
        have hbv : ¬ (e.«prefix».val < 31 ∧ (directed e).toNat = d.val) := by
          rintro ⟨h1, h2⟩
          exact hb ⟨h1, BitVec.eq_of_toNat_eq (by rw [h2]; rfl)⟩
        have h1 : (∃ x ∈ e :: t, x.address.val = d.val) ↔ ∃ x ∈ t, x.address.val = d.val := by simp [hav]
        have h2 : (∃ x ∈ e :: t, x.«prefix».val < 31 ∧ (directed x).toNat = d.val) ↔
            ∃ x ∈ t, x.«prefix».val < 31 ∧ (directed x).toNat = d.val := by simp [hbv]
        simp only [h1, h2]

/-- Functional specification of `v4.Host.addressed4` under universal-MTU `ConfigOk`. -/
theorem addressed4_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (hg4le : host.groups4_len.val ≤ 8) (hg4eq : host.groups4.val.take host.groups4_len.val = g4)
    (hany : host.config.any_ip = false)
    (s d : U32) (link : fictionet_interface_packets.LinkCast) :
    v4.Host.addressed4 mem host s d link ⦃ r =>
      r =
        if SrcBad4 e4 s d then .Not
        else if IsLocal4 e4 d then final4F g4 d .Ours link
        else if IsBcast4 e4 d then .Broadcast
        else if IsGroup4 g4 d then .Multicast
        else .Not ⦄ := by
  unfold v4.Host.addressed4
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  step as ⟨i2, hi2, _⟩
  have eiv : i.val = s.val / 268435456 := by rw [hi, Nat.shiftRight_eq_div_pow]
  have ei1v : i1.val = s.val / 16777216 := by rw [hi1, Nat.shiftRight_eq_div_pow]
  have ei2v : i2.val = d.val / 16777216 := by rw [hi2, Nat.shiftRight_eq_div_pow]
  by_cases hbad : ((i >= 14#u32) || (i1 = 127#u32)) || (i2 = 127#u32)
  · simp only [hbad, ↓reduceIte, WP.spec_ok]
    have hsb : SrcBad4 e4 s d := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
      rcases hbad with (h | h) | h
      · left; rw [← eiv]; scalar_tac
      · right; left; rw [← ei1v, h]; rfl
      · right; right; left; rw [← ei2v, h]; rfl
    simp [hsb]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    have hnb : ¬ (14 ≤ s.val / 268435456 ∨ s.val / 16777216 = 127 ∨ d.val / 16777216 = 127) := by
      rintro (h | h | h)
      · exact hbad (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; scalar_tac)
      · exact hbad (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; right; exact UScalar.eq_of_val_eq (by rw [ei1v, h]; rfl))
      · exact hbad (by simp only [Bool.or_eq_true, decide_eq_true_eq]; right; exact UScalar.eq_of_val_eq (by rw [ei2v, h]; rfl))
    have hmax : core.num.U32.MAX.val = 4294967295 := by decide
    have hown_facts : ∀ e ∈ e4, e.address.val ≠ 4294967295 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 3758096385 := by
      intro e he
      obtain ⟨_, h0, _, h224, _, _⟩ := hok.2.2.2.2.2.1 e he
      omega
    have hdir_ne : ∀ e ∈ e4, ∀ f ∈ e4, f.«prefix».val < 31 → e.address.val ≠ (directed f).toNat :=
      fun e he f hf hp => (hok.2.2.2.2.2.1 e he).2.2.2.2.2 f hf hp
    have hg4_14 : ∀ g ∈ g4, g.val / 268435456 = 14 := fun g hg => (hok.2.2.2.2.2.2.2.1 g hg).1
    have hrun : ∀ (c0 : v4.Cast4),
        (do
          let addresses ← mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4
          v4.Host.addressed4_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
            host.last4 host.last6 host.identification host.limit host.limit4 host.icmp host.payload_max
            host.routes4_len host.routes6_len host.now host.last4_until host.last6_until
            host.routes4 host.routes6 host.want_wake host.redirect4_src host.redirect4_dst
            host.redirect4_tos host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
            host.groups4 host.groups6 s d link c0 addresses 0#usize) ⦃ r =>
          r =
            if ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val then .Not
            else final4F g4 d (e4.foldl (fun acc e => classify4F acc e d) c0) link ⦄ := by
      intro c0
      rw [hs4, bind_ok]
      apply WP.spec_mono (addressed4_loop_spec mem host g4 hany hg4le hg4eq s d link s4 hs4le host.v4_len.val 0#usize c0 (by simp))
      intro r hr
      rw [hr]
      have hdrop0 : (s4.val.take host.v4_len.val).drop (0#usize : Usize).val = e4 := by
        simp [hs4eq]
      rw [hdrop0]
      have hiff : (∃ e ∈ e4, e.«prefix».val < 31 ∧ directed e = s.bv) ↔
          (∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) := by
        constructor <;> rintro ⟨e, he, hp, hd⟩ <;> refine ⟨e, he, hp, ?_⟩
        · rw [hd]; rfl
        · exact BitVec.eq_of_toNat_eq (by rw [hd]; rfl)
      by_cases hsb' : ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val
      · simp [hiff.mpr hsb', hsb']
      · simp [mt hiff.mp hsb', hsb']
    by_cases hbc0 : (d = core.num.U32.MAX) || (d = 0#u32)
    · simp only [hbc0, ↓reduceIte, bind_ok]
      apply WP.spec_mono (hrun .Broadcast)
      intro r hr
      have hd0m : d.val = 4294967295 ∨ d.val = 0 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbc0
        rcases hbc0 with h | h <;> [left; right] <;> rw [h]
        · exact hmax
        · rfl
      have hnot_loc : ¬ IsLocal4 e4 d := by
        rintro ⟨e, he, h⟩
        rcases hd0m with e1 | e1
        · exact (hown_facts e he).1 (h.trans e1)
        · exact (hown_facts e he).2.1 (h.trans e1)
      have hbcast : IsBcast4 e4 d := by
        rcases hd0m with e1 | e1 <;> [exact Or.inl e1; exact Or.inr (Or.inl e1)]
      rw [hr, foldl_classify4_keep e4 d .Broadcast (by simp)]
      by_cases hsb' : ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val
      · have hsb : SrcBad4 e4 s d := Or.inr (Or.inr (Or.inr hsb'))
        simp [hsb', hsb]
      · have hnsb : ¬ SrcBad4 e4 s d := by
          unfold SrcBad4; rintro (h | h | h | h) <;> [exact hnb (Or.inl h); exact hnb (Or.inr (Or.inl h)); exact hnb (Or.inr (Or.inr h)); exact hsb' h]
        simp [hsb', hnsb, hnot_loc, hbcast, final4F]
    · simp only [hbc0, Bool.false_eq_true, ↓reduceIte]
      have hnd0m : d.val ≠ 4294967295 ∧ d.val ≠ 0 := by
        constructor <;> intro h <;> apply hbc0 <;> simp only [Bool.or_eq_true, decide_eq_true_eq]
        · left; exact UScalar.eq_of_val_eq (by rw [h, hmax])
        · right; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
      by_cases hmc : d = 3758096385#u32
      · rw [ite_eq_left_iff.mpr (fun h => absurd hmc h), bind_ok]
        apply WP.spec_mono (hrun .Multicast)
        intro r hr
        have hdv : d.val = 3758096385 := by rw [hmc]; rfl
        have hnot_loc : ¬ IsLocal4 e4 d := by
          rintro ⟨e, he, h⟩; exact (hown_facts e he).2.2 (h.trans hdv)
        have hnot_bc : ¬ IsBcast4 e4 d := by
          rintro (h | h | ⟨e, he, hp, h⟩)
          · omega
          · omega
          · exact directed_not_mcast e (hok.2.2.2.2.2.1 e he).2.2.2.1 hp (by omega)
        have hgrp : IsGroup4 g4 d := Or.inl hdv
        rw [hr, foldl_classify4_keep e4 d .Multicast (by simp)]
        by_cases hsb' : ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val
        · have hsb : SrcBad4 e4 s d := Or.inr (Or.inr (Or.inr hsb'))
          simp only [hsb', hsb, ↓reduceIte]
        · have hnsb : ¬ SrcBad4 e4 s d := by
            unfold SrcBad4; rintro (h | h | h | h) <;> [exact hnb (Or.inl h); exact hnb (Or.inr (Or.inl h)); exact hnb (Or.inr (Or.inr h)); exact hsb' h]
          simp only [hsb', hnsb, hnot_loc, hnot_bc, hgrp, ↓reduceIte, final4F]
      · simp only [hmc, ↓reduceIte, bind_ok]
        apply WP.spec_mono (hrun .Not)
        intro r hr
        have hnmc : d.val ≠ 3758096385 := fun h => hmc (UScalar.eq_of_val_eq (by rw [h]; rfl))
        rw [hr, foldl_classify4_not e4 d hdir_ne]
        by_cases hsb' : ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val
        · have hsb : SrcBad4 e4 s d := Or.inr (Or.inr (Or.inr hsb'))
          simp only [hsb', hsb, ↓reduceIte]
        · have hnsb : ¬ SrcBad4 e4 s d := by
            unfold SrcBad4; rintro (h | h | h | h) <;> [exact hnb (Or.inl h); exact hnb (Or.inr (Or.inl h)); exact hnb (Or.inr (Or.inr h)); exact hsb' h]
          simp only [hsb', hnsb, ↓reduceIte]
          by_cases hloc : IsLocal4 e4 d
          · have hloc' : ∃ e ∈ e4, e.address.val = d.val := hloc
            simp only [hloc, hloc', ↓reduceIte]
          · have hloc' : ¬ ∃ e ∈ e4, e.address.val = d.val := hloc
            simp only [hloc, hloc', ↓reduceIte]
            have hbc_iff : IsBcast4 e4 d ↔ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = d.val := by
              unfold IsBcast4; simp [hnd0m.1, hnd0m.2]
            by_cases hbc : IsBcast4 e4 d
            · simp only [hbc, hbc_iff.mp hbc, ↓reduceIte, final4F]
            · simp only [hbc, mt hbc_iff.mpr hbc, ↓reduceIte, final4F]
              by_cases hmem : d ∈ g4
              · have hd14 : d.val / 268435456 = 14 := hg4_14 d hmem
                have hgrp : IsGroup4 g4 d := Or.inr hmem
                simp [hd14, hmem, hgrp]
              · have hngrp : ¬ IsGroup4 g4 d := by unfold IsGroup4; simp [hnmc, hmem]
                simp [hmem, hngrp]

private theorem broadcast4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (x : U32) :
    (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 x.val) = true ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = x.val := by
  rw [hostOf_broadcast4]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hp, hbytes⟩
    exact ⟨e, he, hp, (natBytes4_inj x.val (directed e).toNat (u32_lt x) (directed e).isLt hbytes).symm⟩
  · rintro ⟨e, he, hp, hv⟩
    exact ⟨e, he, hp, by rw [hv]⟩

private theorem local4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (x : U32) :
    (hostOf c e4 e6 g4 g6).local4 (natBytes 4 x.val) = true ↔ IsLocal4 e4 x := by
  rw [hostOf_local4]
  simp only [IsLocal4, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hbytes⟩
    exact ⟨e, he, (natBytes4_inj x.val e.address.val (u32_lt x) (u32_lt e.address) hbytes).symm⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, he, by rw [hv]⟩

private theorem groups4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (x : U32) :
    (hostOf c e4 e6 g4 g6).groups4 (natBytes 4 x.val) = true ↔ IsGroup4 g4 x := by
  have hall : ([224, 0, 0, 1] : List UInt8) = natBytes 4 3758096385 := by decide
  rw [hostOf_groups4]
  simp only [IsGroup4, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, hall]
  constructor
  · rintro (h | ⟨g, hg, hbytes⟩)
    · exact Or.inl (natBytes4_inj x.val 3758096385 (u32_lt x) (by omega) h)
    · have hv := natBytes4_inj x.val g.val (u32_lt x) (u32_lt g) hbytes
      exact Or.inr (UScalar.eq_of_val_eq hv ▸ hg)
  · rintro (h | hx)
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨x, hx, rfl⟩

private theorem zero4_natBytes (x : U32) : zero4 (natBytes 4 x.val) = true ↔ x.val = 0 := by
  have h0 : ([0, 0, 0, 0] : List UInt8) = natBytes 4 0 := by decide
  simp only [zero4, beq_iff_eq, h0]
  exact ⟨fun h => natBytes4_inj x.val 0 (u32_lt x) (by omega) h, fun h => by rw [h]⟩

private theorem limited4_natBytes (x : U32) : limited4 (natBytes 4 x.val) = true ↔ x.val = 4294967295 := by
  have hm : ([255, 255, 255, 255] : List UInt8) = natBytes 4 4294967295 := by decide
  simp only [limited4, beq_iff_eq, hm]
  exact ⟨fun h => natBytes4_inj x.val 4294967295 (u32_lt x) (by omega) h, fun h => by rw [h]⟩

private theorem loopback4_natBytes (x : U32) : loopback4 (natBytes 4 x.val) = true ↔ x.val / 16777216 = 127 := by
  unfold loopback4
  have h0 : byteAt (natBytes 4 x.val) 0 = x.val / 16777216 := by
    have := u32_lt x
    simp [natBytes, byteAt]; omega
  rw [h0]; simp

private theorem multicast4_natBytes (x : U32) : multicast4 (natBytes 4 x.val) = true ↔ x.val / 268435456 = 14 := by
  unfold multicast4
  have h0 : byteAt (natBytes 4 x.val) 0 = x.val / 16777216 := by
    have := u32_lt x
    simp [natBytes, byteAt]; omega
  rw [h0]; simp; omega

private theorem classE4_natBytes (x : U32) : classE4 (natBytes 4 x.val) = true ↔ 15 ≤ x.val / 268435456 := by
  unfold classE4
  have hlt := u32_lt x
  have h0 : byteAt (natBytes 4 x.val) 0 = x.val / 16777216 := by
    simp [natBytes, byteAt]; omega
  rw [h0]; simp; omega

private theorem broadcastTo4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (d : U32) :
    broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 d.val) = true ↔ IsBcast4 e4 d := by
  unfold broadcastTo4 IsBcast4
  simp only [Bool.or_eq_true, limited4_natBytes, zero4_natBytes, broadcast4_hostOf_iff]
  tauto

private theorem validSource4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (s : U32) :
    validSource4 (hostOf c e4 e6 g4 g6) (natBytes 4 s.val) = true ↔
      ¬ (14 ≤ s.val / 268435456 ∨ s.val / 16777216 = 127 ∨
        ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) := by
  unfold validSource4
  have hlt := u32_lt s
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    limited4_natBytes, broadcast4_hostOf_iff, multicast4_natBytes, loopback4_natBytes, classE4_natBytes]
  constructor
  · rintro ⟨⟨⟨⟨hnlim, hnbc⟩, hnmc⟩, hnlb⟩, hne⟩
    rintro (h14 | h127 | hdir)
    · have : s.val / 268435456 = 14 ∨ 15 ≤ s.val / 268435456 := by omega
      rcases this with h | h
      · exact hnmc h
      · exact hne h
    · exact hnlb h127
    · exact hnbc hdir
  · intro h
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro hlim; exact h (Or.inl (by omega))
    · intro hdir; exact h (Or.inr (Or.inr hdir))
    · intro hmc; exact h (Or.inl (by omega))
    · intro hlb; exact h (Or.inr (Or.inl hlb))
    · intro he; exact h (Or.inl (by omega))

private theorem destined4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (hok : ConfigOk c e4 e6 g4 g6) (d : U32) :
    destined4 (hostOf c e4 e6 g4 g6) (natBytes 4 d.val) = true ↔
      d.val / 16777216 ≠ 127 ∧ (IsLocal4 e4 d ∨ IsBcast4 e4 d ∨ IsGroup4 g4 d) := by
  unfold destined4
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    loopback4_natBytes, local4_hostOf_iff, broadcastTo4_hostOf_iff, groups4_hostOf_iff, multicast4_natBytes]
  constructor
  · rintro ⟨h127, (hl | hb) | ⟨_, hg⟩⟩
    · exact ⟨h127, Or.inl hl⟩
    · exact ⟨h127, Or.inr (Or.inl hb)⟩
    · exact ⟨h127, Or.inr (Or.inr hg)⟩
  · rintro ⟨h127, hl | hb | hg⟩
    · exact ⟨h127, Or.inl (Or.inl hl)⟩
    · exact ⟨h127, Or.inl (Or.inr hb)⟩
    · refine ⟨h127, Or.inr ⟨?_, hg⟩⟩
      rcases hg with h | hm
      · omega
      · exact (hok.2.2.2.2.2.2.2.1 d hm).1

private theorem local4_facts (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6) (d : U32) (hl : IsLocal4 e4 d) :
    ¬ IsBcast4 e4 d ∧ d.val / 268435456 < 14 ∧ d.val / 16777216 ≠ 0 ∧ d.val / 16777216 ≠ 127 := by
  obtain ⟨e, he, hv⟩ := hl
  obtain ⟨_, h0, h127, h224, _, hnd⟩ := hok.2.2.2.2.2.1 e he
  refine ⟨?_, by omega, by omega, by omega⟩
  rintro (h1 | h2 | ⟨f, hf, hp, hd⟩)
  · omega
  · omega
  · exact hnd f hf hp (by omega)

/-- `addressed4` returns non-`Not` iff `Addressed4 (hostOf c e4 e6 g4 g6)` holds. -/
theorem addressed4_iff_spec (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6) (w : List UInt8) (hw : 20 ≤ w.length)
    (s d : U32) (hs : s.val = v4Src w) (hd : d.val = v4Dst w)
    (link : fictionet_interface_packets.LinkCast) :
    let cast :=
      if SrcBad4 e4 s d then v4.Cast4.Not
      else if IsLocal4 e4 d then final4F g4 d .Ours link
      else if IsBcast4 e4 d then .Broadcast
      else if IsGroup4 g4 d then .Multicast
      else .Not
    (cast ≠ .Not ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link)) ∧
    (cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsLocal4 e4 d ∧ link ≠ .Broadcast) ∧
    (cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsBcast4 e4 d ∧ ¬ IsLocal4 e4 d) ∧
    (cast = .Multicast ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsGroup4 g4 d ∧ ¬ IsLocal4 e4 d ∧ ¬ IsBcast4 e4 d) := by
  have hsrc_eq : source4 w = natBytes 4 s.val := by
    have h4 : (source4 w).length = 4 := by simp [source4, slice]; omega
    have h := natBytes_addr4 (source4 w) h4
    rw [← h]; congr 1
    simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (source4 w) 0 4 = s.val := by
      rw [hs]; unfold source4 v4Src be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt s)]
  have hdst_eq : destination4 w = natBytes 4 d.val := by
    have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
    have h := natBytes_addr4 (destination4 w) h4
    rw [← h]; congr 1
    simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (destination4 w) 0 4 = d.val := by
      rw [hd]; unfold destination4 v4Dst be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt d)]
  have hgrp_14 : IsGroup4 g4 d → d.val / 268435456 = 14 := by
    rintro (h | hm)
    · omega
    · exact (hok.2.2.2.2.2.2.2.1 d hm).1
  have haddr : Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ↔
      ¬ SrcBad4 e4 s d ∧ (IsLocal4 e4 d ∨ IsBcast4 e4 d ∨ IsGroup4 g4 d) ∧
      (link = .Broadcast → IsBcast4 e4 d ∨ d.val / 268435456 = 14) := by
    unfold Addressed4 SrcBad4
    rw [hsrc_eq, hdst_eq, destined4_hostOf_iff c e4 e6 g4 g6 hok, validSource4_hostOf_iff,
      Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
    have hlink : castOf link = .broadcast ↔ link = .Broadcast := by cases link <;> simp [castOf]
    rw [hlink]
    constructor
    · rintro ⟨⟨hd127, hdest⟩, hvs, hbc⟩
      refine ⟨?_, hdest, hbc⟩
      rintro (h14 | hs127 | hd | hdir)
      · exact hvs (Or.inl h14)
      · exact hvs (Or.inr (Or.inl hs127))
      · exact hd127 hd
      · exact hvs (Or.inr (Or.inr hdir))
    · rintro ⟨hnsb, hdest, hbc⟩
      refine ⟨⟨fun h => hnsb (Or.inr (Or.inr (Or.inl h))), hdest⟩, ?_, hbc⟩
      rintro (h14 | hs127 | hdir)
      · exact hnsb (Or.inl h14)
      · exact hnsb (Or.inr (Or.inl hs127))
      · exact hnsb (Or.inr (Or.inr (Or.inr hdir)))
  dsimp only
  by_cases hsb : SrcBad4 e4 s d
  · simp [hsb, haddr]
  · by_cases hloc : IsLocal4 e4 d
    · obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok d hloc
      cases link <;> simp [hsb, hloc, final4F, haddr, hnb, show ¬ d.val / 268435456 = 14 by omega]
    · by_cases hbc : IsBcast4 e4 d
      · simp [hsb, hloc, hbc, haddr]
      · by_cases hmc : IsGroup4 g4 d
        · simp [hsb, hloc, hbc, hmc, haddr, hgrp_14 hmc]
        · simp [hsb, hloc, hbc, hmc, haddr]

/-! ## `v4.send` specification -/

private theorem drop_setSlice_same {α : Type} (l s : List α) (n : Nat) (h : n + s.length ≤ l.length) :
    (l.setSlice! n s).drop n = s ++ l.drop (n + s.length) := by
  unfold List.setSlice!
  have h1 : (l.take n).length = n := List.length_take_of_le (by omega)
  rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
  simp [Nat.min_eq_left (by omega : s.length ≤ l.length - n)]

private theorem v4_icmp_write_ok (msg : fictionet_proto_ip.icmp.Message) (s2 : Slice U8)
    (hlen8 : 8 ≤ s2.length)
    (hmsg : match msg with
      | .V4EchoReply _ => True
      | .V4DestinationUnreachable code .Unused => code.val = 2 ∨ code.val = 3
      | .V4TimeExceeded code => code.val = 1
      | _ => False) :
    ∃ o', fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s2 =
      ok ((core.result.Result.Ok 8#usize : core.result.Result Usize fictionet_proto_ip.icmp.Error), o') := by
  have hbr : ∀ {α ε} (x : α),
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result α ε) =
        ok (.Continue x) := fun _ => rfl
  have hge8 : ¬ Slice.len s2 < 8#usize := by scalar_tac
  cases msg with
  | V4EchoReply e =>
    obtain ⟨o1, ho1, ho1l⟩ := ok_of_spec (show Slice.update s2 0#usize 0#u8 ⦃ o => o.length = s2.length ⦄ by
      step as ⟨o, ho⟩; simp [Slice.length, ho])
    obtain ⟨o2, ho2, ho2l⟩ := ok_of_spec (show Slice.update o1 1#usize 0#u8 ⦃ o => o.length = s2.length ⦄ by
      step as ⟨o, ho⟩; simp [Slice.length, ho, ho1l])
    obtain ⟨o3, ho3, _, ho3l⟩ := ok_of_spec (IcmpChecksum.put16_spec o2 2#usize 0#u16 (by scalar_tac))
    obtain ⟨o4, ho4, _, _⟩ := ok_of_spec (IcmpWrite.put_fields_spec (.V4EchoReply e) o3 (by
      simp only [IcmpWrite.fieldsOf, Wire.beBytes, List.length_append, List.length_cons, List.length_nil]
      have : o3.val.length = o3.length := rfl; omega))
    refine ⟨o4, ?_⟩
    unfold fictionet_proto_ip.icmp.write
    have hcc : fictionet_proto_ip.icmp.check_sent_code .V4 0#u8 0#u8 = ok (.Ok ()) := by
      unfold fictionet_proto_ip.icmp.check_sent_code
      exact ite_eq_left_iff.mpr (fun h => absurd (le_refl 0#u8) h)
    have hcm : fictionet_proto_ip.icmp.check_next_hop_mtu (.V4EchoReply e) = ok (.Ok ()) := rfl
    have hsl : fictionet_proto_ip.icmp.sent_length (.V4EchoReply e) = ok (.Ok 8#usize) := rfl
    rw [show fictionet_proto_ip.icmp.kind_and_code (.V4EchoReply e) = ok (.V4, 0#u8, 0#u8) from rfl, bind_ok]
    change (do
      let r ← fictionet_proto_ip.icmp.check_sent_code .V4 0#u8 0#u8
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => do
        let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu (.V4EchoReply e)
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ => do
          let r2 ← fictionet_proto_ip.icmp.sent_length (.V4EchoReply e)
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val =>
            if Slice.len s2 < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s2)
            else do
              let out1 ← Slice.update s2 0#usize 0#u8
              let out2 ← Slice.update out1 1#usize 0#u8
              let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
              let out4 ← fictionet_proto_ip.icmp.put_fields (.V4EchoReply e) out3
              ok (core.result.Result.Ok val, out4)
          | .Break res => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
            ok (r3, s2)
        | .Break res => do
          let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
          ok (r3, s2)
      | .Break res => do
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
          (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
        ok (r3, s2)) = ok (.Ok 8#usize, o4)
    rw [hcc, bind_ok, hbr, bind_ok, hcm, bind_ok, hbr, bind_ok, hsl, bind_ok, hbr, bind_ok]
    exact Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hge8)) (by
      rw [ho1, bind_ok, ho2, bind_ok, ho3, bind_ok, ho4, bind_ok])
  | V4DestinationUnreachable code mtu =>
    cases mtu with
    | Mtu _ => exact False.elim hmsg
    | Unused =>
      have hcode_le : code.val ≤ 15 := by rcases hmsg with h | h <;> omega
      obtain ⟨o1, ho1, ho1l⟩ := ok_of_spec (show Slice.update s2 0#usize 3#u8 ⦃ o => o.length = s2.length ⦄ by
        step as ⟨o, ho⟩; simp [Slice.length, ho])
      obtain ⟨o2, ho2, ho2l⟩ := ok_of_spec (show Slice.update o1 1#usize code ⦃ o => o.length = s2.length ⦄ by
        step as ⟨o, ho⟩; simp [Slice.length, ho, ho1l])
      obtain ⟨o3, ho3, _, ho3l⟩ := ok_of_spec (IcmpChecksum.put16_spec o2 2#usize 0#u16 (by scalar_tac))
      obtain ⟨o4, ho4, _, _⟩ := ok_of_spec (IcmpWrite.put_fields_spec (.V4DestinationUnreachable code .Unused) o3 (by
        simp only [IcmpWrite.fieldsOf, Wire.beBytes, List.length_append, List.length_cons, List.length_nil]
        have : o3.val.length = o3.length := rfl; omega))
      refine ⟨o4, ?_⟩
      unfold fictionet_proto_ip.icmp.write
      have hcc : fictionet_proto_ip.icmp.check_sent_code .V4 3#u8 code = ok (.Ok ()) := by
        unfold fictionet_proto_ip.icmp.check_sent_code
        exact ite_eq_left_iff.mpr (fun h => absurd (show code ≤ 15#u8 by exact hcode_le) h)
      have hcm : fictionet_proto_ip.icmp.check_next_hop_mtu (.V4DestinationUnreachable code .Unused) = ok (.Ok ()) := by
        rcases hmsg with h | h
        · rw [show code = 2#u8 from UScalar.eq_of_val_eq (by rw [h]; rfl)]; rfl
        · rw [show code = 3#u8 from UScalar.eq_of_val_eq (by rw [h]; rfl)]; rfl
      have hsl : fictionet_proto_ip.icmp.sent_length (.V4DestinationUnreachable code .Unused) = ok (.Ok 8#usize) := rfl
      rw [show fictionet_proto_ip.icmp.kind_and_code (.V4DestinationUnreachable code .Unused) = ok (.V4, 3#u8, code) from rfl, bind_ok]
      change (do
        let r ← fictionet_proto_ip.icmp.check_sent_code .V4 3#u8 code
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => do
          let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu (.V4DestinationUnreachable code .Unused)
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue _ => do
            let r2 ← fictionet_proto_ip.icmp.sent_length (.V4DestinationUnreachable code .Unused)
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | .Continue val =>
              if Slice.len s2 < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s2)
              else do
                let out1 ← Slice.update s2 0#usize 3#u8
                let out2 ← Slice.update out1 1#usize code
                let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
                let out4 ← fictionet_proto_ip.icmp.put_fields (.V4DestinationUnreachable code .Unused) out3
                ok (core.result.Result.Ok val, out4)
            | .Break res => do
              let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
                (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
              ok (r3, s2)
          | .Break res => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
            ok (r3, s2)
        | .Break res => do
          let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
          ok (r3, s2)) = ok (.Ok 8#usize, o4)
      rw [hcc, bind_ok, hbr, bind_ok, hcm, bind_ok, hbr, bind_ok, hsl, bind_ok, hbr, bind_ok]
      exact Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hge8)) (by
        rw [ho1, bind_ok, ho2, bind_ok, ho3, bind_ok, ho4, bind_ok])
  | V4TimeExceeded code =>
    have hcode1 : code = 1#u8 := UScalar.eq_of_val_eq (by rw [hmsg]; rfl)
    subst hcode1
    obtain ⟨o1, ho1, ho1l⟩ := ok_of_spec (show Slice.update s2 0#usize 11#u8 ⦃ o => o.length = s2.length ⦄ by
      step as ⟨o, ho⟩; simp [Slice.length, ho])
    obtain ⟨o2, ho2, ho2l⟩ := ok_of_spec (show Slice.update o1 1#usize 1#u8 ⦃ o => o.length = s2.length ⦄ by
      step as ⟨o, ho⟩; simp [Slice.length, ho, ho1l])
    obtain ⟨o3, ho3, _, ho3l⟩ := ok_of_spec (IcmpChecksum.put16_spec o2 2#usize 0#u16 (by scalar_tac))
    obtain ⟨o4, ho4, _, _⟩ := ok_of_spec (IcmpWrite.put_fields_spec (.V4TimeExceeded 1#u8) o3 (by
      simp only [IcmpWrite.fieldsOf, Wire.beBytes, List.length_append, List.length_cons, List.length_nil]
      have : o3.val.length = o3.length := rfl; omega))
    refine ⟨o4, ?_⟩
    unfold fictionet_proto_ip.icmp.write
    have hcc : fictionet_proto_ip.icmp.check_sent_code .V4 11#u8 1#u8 = ok (.Ok ()) := by
      unfold fictionet_proto_ip.icmp.check_sent_code
      exact ite_eq_left_iff.mpr (fun h => absurd (le_refl 1#u8) h)
    have hcm : fictionet_proto_ip.icmp.check_next_hop_mtu (.V4TimeExceeded 1#u8) = ok (.Ok ()) := rfl
    have hsl : fictionet_proto_ip.icmp.sent_length (.V4TimeExceeded 1#u8) = ok (.Ok 8#usize) := rfl
    rw [show fictionet_proto_ip.icmp.kind_and_code (.V4TimeExceeded 1#u8) = ok (.V4, 11#u8, 1#u8) from rfl, bind_ok]
    change (do
      let r ← fictionet_proto_ip.icmp.check_sent_code .V4 11#u8 1#u8
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => do
        let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu (.V4TimeExceeded 1#u8)
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ => do
          let r2 ← fictionet_proto_ip.icmp.sent_length (.V4TimeExceeded 1#u8)
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val =>
            if Slice.len s2 < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s2)
            else do
              let out1 ← Slice.update s2 0#usize 11#u8
              let out2 ← Slice.update out1 1#usize 1#u8
              let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
              let out4 ← fictionet_proto_ip.icmp.put_fields (.V4TimeExceeded 1#u8) out3
              ok (core.result.Result.Ok val, out4)
          | .Break res => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
            ok (r3, s2)
        | .Break res => do
          let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
          ok (r3, s2)
      | .Break res => do
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
          (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
        ok (r3, s2)) = ok (.Ok 8#usize, o4)
    rw [hcc, bind_ok, hbr, bind_ok, hcm, bind_ok, hbr, bind_ok, hsl, bind_ok, hbr, bind_ok]
    exact Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hge8)) (by
      rw [ho1, bind_ok, ho2, bind_ok, ho3, bind_ok, ho4, bind_ok])
  | _ => exact False.elim hmsg

/-- `v4::send`: builds an atomic (`DF=1, ID=0`) ICMPv4 message inside an IPv4 header
and queues it in `host.icmp`. Preserves `IpInv` on every branch and, whenever a
frame is queued, yields the exact `Ipv4Datagram` + `OwedFrameOk` + `Carries4`
(unconditionally via `firstHop4_of_hop4For`, with zero routing side-conditions). -/
theorem v4_send_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (x : Icmp4Message)
    (hmsg_ok : match msg with
      | .V4EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire data.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          x = .destinationUnreachable code.bv none (wire data.val)
      | .V4TimeExceeded code => code.val = 1 ∧ x = .timeExceeded code.bv (wire data.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ | .V4ParameterProblem _ _ =>
          (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
          v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max) :
    ∃ h', v4.send mem s.host (from_, to_) msg data = ok h' ∧
      h'.config = s.host.config ∧ h'.v4 = s.host.v4 ∧ h'.v4_len = s.host.v4_len ∧
      h'.v6 = s.host.v6 ∧ h'.v6_len = s.host.v6_len ∧ h'.last4 = s.host.last4 ∧
      h'.last6 = s.host.last6 ∧ h'.limit = s.host.limit ∧ h'.limit4 = s.host.limit4 ∧
      h'.now = s.host.now ∧ h'.payload_max = s.host.payload_max ∧
      h'.redirect4_src = s.host.redirect4_src ∧ h'.redirect4_dst = s.host.redirect4_dst ∧
      h'.redirect4_tos = s.host.redirect4_tos ∧ h'.redirect4_set = s.host.redirect4_set ∧
      h'.redirect4_gw = s.host.redirect4_gw ∧ h'.groups4_len = s.host.groups4_len ∧
      h'.groups6_len = s.host.groups6_len ∧ h'.groups4 = s.host.groups4 ∧
      h'.groups6 = s.host.groups6 ∧ h'.want_wake = s.host.want_wake ∧
      (((c.mtu.val < 28 + data.length ∨
          hop4For c e4 (redirOf s.host) from_ to_ 0#u8 = none ∨
          s.host.icmp.len.val = s.host.icmp.count.val) ∧
        IpInv mem c e4 e6 g4 g6 { s with host := h' } q) ∨
       (∃ nh f out,
         28 + data.length ≤ c.mtu.val ∧
         hop4For c e4 (redirOf s.host) from_ to_ 0#u8 = some nh ∧
         s.host.icmp.len.val < s.host.icmp.count.val ∧
         Carries4 out f ∧
         Ipv4Whole out ∧
         out.header.ihl.toNat = 5 ∧
         out.header.tos.toNat = 0 ∧
         out.header.totalLength.toNat = 28 + data.length ∧
         out.header.identification.toNat = 0 ∧
         out.header.df = true ∧
         out.header.mf = false ∧
         out.header.fragmentOffset.toNat = 0 ∧
         out.header.ttl.toNat = c.hop_limit.val ∧
         out.header.protocol.toNat = 1 ∧
         out.header.src = from_.bv ∧
         out.header.dst = to_.bv ∧
         out.header.options = [] ∧
         Icmp4Encodes x out.payload ∧
         f.nextHop = natBytes 4 nh.val ∧
         f.bytes.length = 28 + data.length ∧
         f.tos = 0 ∧
         OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f ∧
         IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f)))) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hmtu_lo, hmtu_hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg : s.host.config = c := hinv.cfgEq
  have hadd_c : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max := hinv.icmpCountHalf
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hstep_len : v4.HEADER + 8#usize = ok 28#usize := by
    rw [hhdr4]
    have h : 20#usize + 8#usize ⦃ x => x.val = 28 ⦄ := by step as ⟨x, hx⟩; exact hx
    obtain ⟨x, hx, hxv⟩ := ok_of_spec h
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
  obtain ⟨lenU, hadd_len, hlenU_val⟩ := ok_of_spec
    (show 28#usize + Slice.len data ⦃ x => x.val = 28 + data.length ⦄ by
      step as ⟨x, hx⟩; rw [hx]; simp [Slice.len, Slice.length])
  have hv4_send_let : v4.send mem s.host (from_, to_) msg data = (do
      let i ← v4.HEADER + 8#usize
      let i1 := Slice.len data
      let length ← i + i1
      if length > s.host.config.mtu then ok s.host
      else
        let o ← Host.next_hop4_for mem s.host from_ to_ 0#u8
        match o with
        | none => ok s.host
        | some hop =>
          let (o1, slot_back) ← icmp.Icmp.slot mem s.host.icmp
          match o1 with
          | none => let i2 := slot_back none; ok { s.host with icmp := i2 }
          | some place =>
            let i2 := Slice.len place
            if length > i2 then let i3 := slot_back o1; ok { s.host with icmp := i3 }
            else
              let (out, index_mut_back) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) place
                  { «end» := length }
              let (s0, index_mut_back1) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out
                  { start := i }
              let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 data
              let out1 := index_mut_back1 s1
              let (s2, index_mut_back2) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out1
                  { start := v4.HEADER }
              let (r, s3) ←
                fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s2
              let (b, s4) ←
                match r with
                | core.result.Result.Ok i3 =>
                  do
                  let b1 ← match i3.val with
                             | 8 => ok true
                             | _ => ok false
                  ok (b1, s3)
                | core.result.Result.Err _ => ok (false, s3)
              if b then
                let out2 := index_mut_back2 s4
                let (s5, index_mut_back3) ←
                  core.slice.index.Slice.index_mut
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out2
                    { start := v4.HEADER }
                let (_, s6) ← fictionet_proto_ip.icmp.seal4 s5
                let out3 := index_mut_back3 s6
                let (b1, out4) ←
                  fictionet_proto_ip.ipv4.write out3
                    { tos := 0#u8, identification := 0#u16,
                      dont_fragment := true, ttl := s.host.config.hop_limit,
                      protocol := v4.ICMP, source := from_, destination := to_ }
                if b1 then
                  let place1 := index_mut_back out4
                  let i3 := slot_back (some place1)
                  let i4 ← icmp.Icmp.push mem i3 length hop
                  ok { s.host with icmp := i4 }
                else
                  let place1 := index_mut_back out4
                  let i3 := slot_back (some place1)
                  ok { s.host with icmp := i3 }
              else
                let out2 := index_mut_back2 s4
                let place1 := index_mut_back out2
                let i3 := slot_back (some place1)
                ok { s.host with icmp := i3 }) := rfl
  by_cases hgt_mtu : lenU > s.host.config.mtu
  · have hbig : c.mtu.val < 28 + data.length := by rw [hcfg] at hgt_mtu; scalar_tac
    refine ⟨s.host, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inl ⟨Or.inl hbig, hinv⟩⟩
    rw [hv4_send_let, hstep_len, bind_ok]; dsimp only
    rw [hadd_len, bind_ok]; simp only [hgt_mtu, ↓reduceIte]
  · have hle_mtu : 28 + data.length ≤ c.mtu.val := by rw [hcfg] at hgt_mtu; scalar_tac
    have hfit_sz : 28 + data.length ≤ s.host.icmp.size.val := Nat.le_trans hle_mtu hinv.icmpSize.1
    obtain ⟨hop, hhop, hhop_eq⟩ := ok_of_spec
      (next_hop4_for_spec mem s.host s4 hs4 hs4le hinv.defaults.2.1 from_ to_ 0#u8)
    rw [hcfg, hs4eq] at hhop_eq
    cases hcase : hop4For c e4 (redirOf s.host) from_ to_ 0#u8 with
    | none =>
      rw [hcase] at hhop_eq; simp only [Option.map_none] at hhop_eq; subst hhop_eq
      refine ⟨s.host, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inl ⟨Or.inr (Or.inl rfl), hinv⟩⟩
      rw [hv4_send_let, hstep_len, bind_ok]; dsimp only
      rw [hadd_len, bind_ok]; simp only [hgt_mtu, ↓reduceIte, hhop, bind_ok]
    | some nh =>
      rw [hcase] at hhop_eq; simp only [Option.map_some] at hhop_eq; subst hhop_eq
      by_cases hfull : s.host.icmp.len.val = s.host.icmp.count.val
      · obtain ⟨back, hslot, hback_eq⟩ :=
          slot_full mem s.host.icmp q.owed hinv.owed hadd_c hfull
        let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with icmp := back none }
        have hinv' : IpInv mem c e4 e6 g4 g6 { s with host := h' } q :=
          { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
            pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
            groups4 := hinv.groups4, groups6 := hinv.groups6,
            last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
            reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
            owed := by simpa [h', hback_eq] using hinv.owed,
            icmpCountHalf := by simpa [h', hback_eq] using hinv.icmpCountHalf,
            icmpSize := by simpa [h', hback_eq] using hinv.icmpSize,
            owedOk := hinv.owedOk, limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow,
            paths := hinv.paths, sent4Atomic := hinv.sent4Atomic,
            noIpsec := hinv.noIpsec, defaults := hinv.defaults }
        refine ⟨h', ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          Or.inl ⟨Or.inr (Or.inr hfull), hinv'⟩⟩
        rw [hv4_send_let, hstep_len, bind_ok]; dsimp only
        rw [hadd_len, bind_ok]; simp only [hgt_mtu, ↓reduceIte, hhop, bind_ok, hslot]; rfl
      · have hlt_c : s.host.icmp.len.val < s.host.icmp.count.val := by
          have := hinv.owed.2.2.1; omega
        obtain ⟨place, back, hslot, hplen, hback_all⟩ :=
          slot_push mem hinv.memLaws s.host.icmp q.owed hinv.owed hadd_c hlt_c
        have hngt : ¬ (lenU > Slice.len place) := by
          have : (Slice.len place).val = s.host.icmp.size.val := by simpa [Slice.len, Slice.length] using hplen
          scalar_tac
        have hlen_le_pl : lenU.val ≤ place.length := by rw [hplen]; simpa [hlenU_val] using hfit_sz
        obtain ⟨⟨out0, back0⟩, hidx0, hout0_eq, hout0_len, hback0⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
              place { «end» := lenU } ⦃ p =>
              p.1.val = place.val.slice 0 lenU.val ∧ p.1.length = lenU.val ∧
              ∀ s', (p.2 s').val = place.val.setSlice! 0 s'.val ⦄ by
          step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        obtain ⟨⟨s_d, back1⟩, hidx1, hsd_eq, hsd_len, hback1⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
              out0 { start := 28#usize } ⦃ p =>
              p.1.val = out0.val.drop 28 ∧ p.1.length = out0.length - 28 ∧
              ∀ s', (p.2 s').val = out0.val.setSlice! 28 s'.val ⦄ by
          step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        have hsd_eq_d : s_d.length = data.length := by rw [hsd_len, hout0_len, hlenU_val]; omega
        obtain ⟨sd1, hcopy, hsd1_eq⟩ := ok_of_spec (show
            core.slice.Slice.copy_from_slice core.marker.CopyU8 s_d data ⦃ s' => s'.val = data.val ⦄ by
          step as ⟨s', hs'⟩; rw [hs'])
        let out1 := back1 sd1
        have hout1_len : out1.length = 28 + data.length := by
          have : out1.val.length = out0.val.length := by
            simp [out1, hback1, hsd1_eq, List.length_setSlice!]
          simpa [Slice.length, hout0_len, hlenU_val] using this
        have hout1_drop28 : out1.val.drop 28 = data.val := by
          rw [show out1.val = out0.val.setSlice! 28 data.val by simp [out1, hback1, hsd1_eq]]
          have hl0 : out0.val.length = 28 + data.val.length := by
            simpa [Slice.length, hlenU_val] using hout0_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        obtain ⟨⟨s2, back2⟩, hidx2, hs2_eq, hs2_len, hback2⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
              out1 { start := 20#usize } ⦃ p =>
              p.1.val = out1.val.drop 20 ∧ p.1.length = out1.length - 20 ∧
              ∀ s', (p.2 s').val = out1.val.setSlice! 20 s'.val ⦄ by
          step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        have hs2_len_eq : s2.length = 8 + data.length := by rw [hs2_len, hout1_len]; omega
        have hs2_drop8 : s2.val.drop 8 = data.val := by
          rw [hs2_eq, List.drop_drop]; simpa using hout1_drop28
        have hwf_msg : match ({ checksum := 0#u16, message := msg } : fictionet_proto_ip.icmp.Header).message with
            | .V4DestinationUnreachable _ _ | .V4Redirect _ _ | .V4TimeExceeded _ =>
                let q := (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8
                q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q
            | .V4ParameterProblem c p =>
                let q := (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8
                (q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q) ∨
                (c.val = 0 ∧ p.val = 0 ∧ V4BadIhlReportable q)
            | .V4TimestampRequest _ | .V4TimestampReply _ => s2.length = 20
            | .V4InformationRequest _ | .V4InformationReply _ => s2.length = 8
            | _ => True := by
          have hq_eq : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire data.val := by
            rw [← List.map_drop, hs2_drop8]; rfl
          cases msg <;> simp only [hq_eq] at hmsg_ok hquote_ok ⊢
          all_goals trivial
        obtain ⟨⟨r_w, s3⟩, hw_icmp, hwrite_ok⟩ := ok_of_spec
          (IcmpWrite.write_ok_cases { checksum := 0#u16, message := msg } s2)
        have hr_w_ok : ∃ nw : Usize, r_w = .Ok nw ∧ nw.val = 8 ∧ s3.length = s2.length := by
          cases r_w with
          | Ok nw =>
            obtain ⟨_, _, _, _, _, _, _, hnf, _, hs3l, _⟩ := hwrite_ok
            refine ⟨nw, rfl, ?_, hs3l⟩
            cases msg with
            | V4EchoReply e => simp [IcmpWrite.fieldsOf, Wire.beBytes] at hnf; exact hnf
            | V4DestinationUnreachable code mtu =>
              cases mtu with
              | Unused => simp [IcmpWrite.fieldsOf, Wire.beBytes] at hnf; exact hnf
              | Mtu _ => simp at hmsg_ok
            | V4TimeExceeded code => simp [IcmpWrite.fieldsOf, Wire.beBytes] at hnf; exact hnf
            | _ => simp at hmsg_ok
          | Err err =>
            exfalso
            obtain ⟨o', ho'⟩ := v4_icmp_write_ok msg s2 (by omega) (by
              cases msg with
              | V4EchoReply _ => trivial
              | V4DestinationUnreachable code mtu =>
                cases mtu with | Mtu _ => simp at hmsg_ok | Unused => exact hmsg_ok.1
              | V4TimeExceeded code => exact hmsg_ok.1
              | _ => simp at hmsg_ok)
            rw [ho'] at hw_icmp
            have heq : (core.result.Result.Ok 8#usize, o') = (core.result.Result.Err err, s3) := by
              simpa only [Result.ok.injEq] using hw_icmp
            exact absurd (Prod.mk.inj heq).1 (fun h => by cases h)
        obtain ⟨nw, rfl, hnw8, hlen3_s2⟩ := hr_w_ok
        have hlen3_eq : s3.length = 8 + data.length := hlen3_s2.trans hs2_len_eq
        obtain ⟨⟨ok_s, s6⟩, hseal, hlen3, _, _⟩ := ok_of_spec (IcmpChecksum.icmp4_seal s3)
        have hws := IcmpWrite.icmp4_write_seal { checksum := 0#u16, message := msg } s2 hwf_msg
        rw [hw_icmp, bind_ok] at hws
        change (do let (ok', o') ← fictionet_proto_ip.icmp.seal4 s3; ok (core.result.Result.Ok (nw, ok'), o')) ⦃ _ ⦄ at hws
        rw [hseal, bind_ok] at hws
        change ok (core.result.Result.Ok (nw, ok_s), s6) ⦃ _ ⦄ at hws
        rw [WP.spec_ok] at hws
        obtain ⟨hoks, hlen6, hdrop_i, henc_i⟩ := hws
        let out2 := back2 s3
        have hout2_len : out2.length = 28 + data.length := by
          have : out2.val.length = out1.val.length := by simp [out2, hback2, List.length_setSlice!]
          simpa [Slice.length, hout1_len] using this
        obtain ⟨⟨s5, back3⟩, hidx3, hs5_eq, hs5_len, hback3⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
              out2 { start := 20#usize } ⦃ p =>
              p.1.val = out2.val.drop 20 ∧ p.1.length = out2.length - 20 ∧
              ∀ s', (p.2 s').val = out2.val.setSlice! 20 s'.val ⦄ by
          step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        have hs5_is_s3 : s5 = s3 := by
          have hs5_v : s5.val = s3.val := by
            rw [hs5_eq, show out2.val = out1.val.setSlice! 20 s3.val by simp [out2, hback2]]
            have h1 : s3.val.length = 8 + data.length := by simpa [Slice.length] using hlen3_eq
            have h2 : out1.val.length = 28 + data.length := by simpa [Slice.length] using hout1_len
            rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
          have listn_len : ∀ {n : Nat} (x : Data.ListN.ListN U8 n), x.toList.length = n := by
            intro n x
            induction x with
            | nil => rfl
            | cons _ _ ih => simp [Data.ListN.ListN.toList, ih]
          have listn_eq : ∀ {n : Nat} {x y : Data.ListN.ListN U8 n}, x.toList = y.toList → x = y := by
            intro n x y
            induction x with
            | nil => cases y; intro _; rfl
            | cons a xs ih =>
              cases y with
              | cons b ys =>
                intro h
                simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
                rw [h.1, ih h.2]
          cases s5 with | mk l5 a5 b5 =>
          cases s3 with | mk l3 a3 b3 =>
          have hl : l5 = l3 := by
            rw [← listn_len a5, ← listn_len a3]
            exact congrArg List.length hs5_v
          subst hl
          have ha : a5 = a3 := listn_eq hs5_v
          subst ha; rfl
        rw [← hs5_is_s3] at hseal
        let out3 := back3 s6
        have hout3_len : out3.length = 28 + data.length := by
          have : out3.val.length = out2.val.length := by simp [out3, hback3, List.length_setSlice!]
          simpa [Slice.length, hout2_len] using this
        have hout3_drop20 : out3.val.drop 20 = s6.val := by
          rw [show out3.val = out2.val.setSlice! 20 s6.val by simp [out3, hback3]]
          have h1 : s6.val.length = 8 + data.length := by simpa [Slice.length] using hlen6.trans hs2_len_eq
          have h2 : out2.val.length = 28 + data.length := by simpa [Slice.length] using hout2_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        let og4 : fictionet_proto_ip.ipv4.Outgoing :=
          { tos := 0#u8, identification := 0#u16, dont_fragment := true,
            ttl := c.hop_limit, protocol := 1#u8, source := from_, destination := to_ }
        obtain ⟨⟨bw4, out4⟩, hw4, hbw4_spec⟩ := ok_of_spec (Ipv4Write.ipv4_header_write out3 og4)
        have hbw4_t : bw4 = true := by
          cases bw4 with
          | false => exact False.elim (hbw4_spec.2 ⟨by omega, by omega⟩)
          | true => rfl
        subst hbw4_t
        dsimp only at hbw4_spec
        obtain ⟨_, _, hlen4, hdrop4, dg, henc4, hfields4⟩ := hbw4_spec
        obtain ⟨hihl4, htot4, htos4, hid4, _, hdf4, hmf4, hfo4, httl4, hpr4, hsrc4, hdst4, hopts4, hpay4⟩ := hfields4
        have hpay_eq : dg.payload = wire s6.val := by
          rw [hpay4, ← wire_eq, ← wire_drop, hout3_drop20]
        have hx_eq : Icmp4Encodes x dg.payload := by
          rw [hpay_eq]
          have hbv8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u =>
            BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u8_lt u)])
          have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
            BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
          have hd8 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire data.val := by
            rw [← List.map_drop, hs2_drop8]; rfl
          cases msg with
          | V4EchoReply e =>
            simp only at hmsg_ok; subst hmsg_ok
            simpa [wire, hd8, hbv16] using henc_i
          | V4DestinationUnreachable code mtu =>
            cases mtu with
            | Unused =>
              obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe
              simpa [wire, hd8, hbv8] using henc_i
            | Mtu _ => simp at hmsg_ok
          | V4TimeExceeded code =>
            obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe
            simpa [wire, hd8, hbv8] using henc_i
          | _ => simp at hmsg_ok
        let place1 := back0 out4
        have hplace1_len : place1.length = s.host.icmp.size.val := by
          have : place1.val.length = place.val.length := by simp [place1, hback0, List.length_setSlice!]
          simpa [Slice.length, hplen] using this
        have hplace1_take : place1.val.take lenU.val = out4.val := by
          rw [show place1.val = place.val.setSlice! 0 out4.val by simp [place1, hback0]]
          have hl4 : out4.val.length = lenU.val := by simpa [Slice.length, hlenU_val] using hlen4.trans hout3_len
          unfold List.setSlice!
          have hle_p : lenU.val ≤ place.val.length := hlen_le_pl
          simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl4, Nat.min_eq_left hle_p]
          rw [List.take_append_of_le_length (by simp [hl4]), List.take_take, Nat.min_self,
            List.take_of_length_le (by rw [hl4])]
        obtain ⟨_, _, _, _, _, hpush_fn⟩ := hback_all place1 hplace1_len
        obtain ⟨icmp', hpush, howes', hcnt_eq', hsz_eq'⟩ := hpush_fn lenU
          (.V4 (core.num.U32.to_be_bytes nh)) (by simpa [hlenU_val] using hfit_sz)
        have htake_eq : wire (place1.val.take lenU.val) = wire out4.val := by rw [hplace1_take]
        let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, wire out4.val, 0⟩
        have hf_eq : (⟨addrOf (.V4 (core.num.U32.to_be_bytes nh)), wire (place1.val.take lenU.val), 0⟩ : StackBoundary.Frame) = f := by
          simp [f, addrOf, u32_to_be_bytes_wire, htake_eq]
        rw [hf_eq] at howes'
        have hf_len : f.bytes.length = 28 + data.length := by
          dsimp only [f]; rw [wire_length]; exact hlen4.trans hout3_len
        have hnot6 : ¬ (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) := by
          rintro ⟨_, h6⟩
          have hv4_b : v4Version f.bytes = 4 := by
            by_contra hne
            have h1 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) out4.val).length ≥ 1 := by
              change f.bytes.length ≥ 1; omega
            exact henc4.1 .badVersion ⟨h1, hne⟩
          unfold v4Version at hv4_b; omega
        have hkey4_f : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, 0⟩ := by
          have hmd : ipv4Meaning f.bytes true = some dg := henc4.2.2.2.2
          have hlen_ge20 : 20 ≤ f.bytes.length := by omega
          have hsrc_f : source4 f.bytes = natBytes 4 from_.val := by
            have h4 : (source4 f.bytes).length = 4 := by simp [source4, slice]; omega
            have hb_src : v4Src f.bytes = from_.val := by
              unfold ipv4Meaning at hmd; dsimp only at hmd
              split at hmd
              · split at hmd
                · cases hmd
                  have h1 := hsrc4
                  simp only [BitVec.toNat_ofNat] at h1
                  have hlt : v4Src f.bytes < 2 ^ 32 := IpLayerWire.beNat_lt f.bytes 12 4
                  rw [Nat.mod_eq_of_lt hlt] at h1
                  exact h1
                · cases hmd
              · cases hmd
            rw [← natBytes_addr4 (source4 f.bytes) h4]
            congr 1; simp only [addr4, BitVec.toNat_ofNat]
            have hbe : beNat (source4 f.bytes) 0 4 = v4Src f.bytes := by
              unfold source4 v4Src be32
              simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              simp [List.getElem?_take, List.getElem?_drop]
            rw [hbe, hb_src, Nat.mod_eq_of_lt (u32_lt from_)]
          have hdst_f : destination4 f.bytes = natBytes 4 to_.val := by
            have h4 : (destination4 f.bytes).length = 4 := by simp [destination4, slice]; omega
            have hb_dst : v4Dst f.bytes = to_.val := by
              unfold ipv4Meaning at hmd; dsimp only at hmd
              split at hmd
              · split at hmd
                · cases hmd
                  have h1 := hdst4
                  simp only [BitVec.toNat_ofNat] at h1
                  have hlt : v4Dst f.bytes < 2 ^ 32 := IpLayerWire.beNat_lt f.bytes 16 4
                  rw [Nat.mod_eq_of_lt hlt] at h1
                  exact h1
                · cases hmd
              · cases hmd
            rw [← natBytes_addr4 (destination4 f.bytes) h4]
            congr 1; simp only [addr4, BitVec.toNat_ofNat]
            have hbe : beNat (destination4 f.bytes) 0 4 = v4Dst f.bytes := by
              unfold destination4 v4Dst be32
              simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              simp [List.getElem?_take, List.getElem?_drop]
            rw [hbe, hb_dst, Nat.mod_eq_of_lt (u32_lt to_)]
          have htos_f : v4Tos f.bytes = 0 := by
            unfold ipv4Meaning at hmd; dsimp only at hmd
            split at hmd
            · split at hmd
              · cases hmd
                have h1 := htos4
                simp only [BitVec.toNat_ofNat] at h1
                have hlt : v4Tos f.bytes < 256 := Ipv4Decode.byteAt_lt f.bytes 1
                rw [Nat.mod_eq_of_lt hlt] at h1
                exact h1
              · cases hmd
            · cases hmd
          simp [Whole.key4, hsrc_f, hdst_f, htos_f]
        have hhl_f : v4HeaderLen f.bytes = 20 := by
          have hmd : ipv4Meaning f.bytes true = some dg := henc4.2.2.2.2
          unfold ipv4Meaning at hmd; dsimp only at hmd
          split at hmd
          · split at hmd
            · cases hmd
              have h1 := hihl4
              simp only [BitVec.toNat_ofNat] at h1
              have hlt : v4Ihl f.bytes < 16 := by
                unfold v4Ihl; have := Ipv4Decode.byteAt_lt f.bytes 0; omega
              rw [Nat.mod_eq_of_lt hlt] at h1
              unfold v4HeaderLen; omega
            · cases hmd
          · cases hmd
        have howed_f : OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f := by
          unfold OwedFrameOk
          have hdec : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
            decide_eq_false hnot6
          refine ⟨by rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]; omega, rfl,
            fun _ => ⟨dg, by rw [← ipv4Meaning_sending_eq_recv_no_opts _ hhl_f]; exact henc4.2.2.2.2, hdf4, hmf4, hfo4⟩,
            fun st hst => ?_⟩
          rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte, hkey4_f]
          have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) st hst from_ to_ 0#u8
          rw [hcase] at hfh
          exact hfh
        let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with icmp := icmp' }
        have hinv' : IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f)) :=
          { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
            pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
            groups4 := hinv.groups4, groups6 := hinv.groups6,
            last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
            reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
            owed := by simpa [State.owe, h'] using howes',
            icmpCountHalf := by simpa [h', hcnt_eq'] using hinv.icmpCountHalf,
            icmpSize := by simpa [h', hsz_eq'] using hinv.icmpSize,
            owedOk := by
              intro fr hfr
              simp only [State.owe, Option.toList_some, List.mem_append, List.mem_singleton] at hfr
              rcases hfr with hm | rfl
              · exact hinv.owedOk fr hm
              · exact howed_f
            limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow, paths := hinv.paths,
            sent4Atomic := hinv.sent4Atomic, noIpsec := hinv.noIpsec, defaults := hinv.defaults }
        have hcar4 : Carries4 dg f := ⟨henc4, by dsimp only [f]; rw [htos4]; rfl⟩
        have hwhole_dg : Ipv4Whole dg := ⟨hfo4, hmf4⟩
        have hsend_eq : v4.send mem s.host (from_, to_) msg data = ok h' := by
          have step_bind : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β},
              x = ok a → f a = r → (do let y ← x; f y) = r := by
            intro _ _ x a f r hx hf; rw [hx, bind_ok, hf]
          rw [hv4_send_let]
          refine step_bind hstep_len ?_
          refine step_bind hadd_len ?_
          refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hgt_mtu)) ?_
          refine step_bind hhop ?_
          refine step_bind hslot ?_
          refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hngt)) ?_
          refine step_bind hidx0 ?_
          refine step_bind hidx1 ?_
          refine step_bind hcopy ?_
          refine step_bind (by rw [hhdr4]; exact hidx2) ?_
          refine step_bind hw_icmp ?_
          refine step_bind (a := (true, s3)) (by
            change (do let b1 ← (match nw.val with | 8 => ok true | _ => ok false); ok (b1, s3)) = ok (true, s3)
            rw [hnw8]; exact bind_ok true _) ?_
          refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
          refine step_bind (by rw [hhdr4]; exact hidx3) ?_
          refine step_bind hseal ?_
          refine step_bind (by
            rw [hcfg, hicmp_n]
            exact hw4) ?_
          refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
          refine step_bind hpush ?_
          rfl
        refine ⟨h', hsend_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          Or.inr ⟨nh, f, dg, hle_mtu, rfl, hlt_c, hcar4, hwhole_dg,
            hihl4, htos4,
            by rw [htot4, hout3_len], hid4, hdf4, hmf4, hfo4,
            httl4, hpr4,
            BitVec.eq_of_toNat_eq (by simpa using hsrc4),
            BitVec.eq_of_toNat_eq (by simpa using hdst4), hopts4, hx_eq,
            rfl, hf_len, rfl, howed_f, hinv'⟩⟩

/-! ## `v4.datagram`, `v4.quoted`, `v4.reply_target_forbidden`, `v4.on_arrival_net`, `v4.handle_redirect` -/

private theorem datagram_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) (pkt : Slice U8)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hp1 : v4Protocol w ≠ 1)
    (hpkt : wire pkt.val = datagram4 w)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (hcast_ne : cast ≠ .Not)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link))
    (hours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (hbc : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    ∃ dg, v4.datagram mem host h cast link pkt = ok dg ∧
      ∃ spec interfaces, SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec ∧
        InterfaceAddresses (hostOf c e4 e6 g4 g6) false interfaces ∧
        ReadDatagram4 dg (received4 (hostOf c e4 e6 g4 g6) w (castOf link) spec interfaces) := by
  have hdir_nm : ∀ e ∈ e4, e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295 :=
    fun e he hp => (hok.2.2.2.2.2.1 e he).2.2.2.2.1 hp
  have hgroup4_mc : ∀ d, IsGroup4 g4 d → d.val / 2 ^ 28 = 14 := by
    intro d hd; rcases hd with h1 | h2
    · omega
    · exact (hok.2.2.2.2.2.2.2.1 d h2).1
  have htl_le : v4TotalLength w ≤ w.length := hw.2.2.2.2.1
  have h20_le : 20 ≤ v4TotalLength w := by have := hw.2.2.1; have := hw.2.2.2.1; omega
  have hhl_le : v4HeaderLen w ≤ v4TotalLength w := hw.2.2.2.1
  have hsrc_w : source4 (datagram4 w) = source4 w := by
    unfold datagram4 source4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hdst_w : destination4 (datagram4 w) = destination4 w := by
    unfold datagram4 destination4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hhdr_w : header4 (datagram4 w) = header4 w := by
    have hihl_d : v4Ihl (datagram4 w) = v4Ihl w := by
      unfold v4Ihl datagram4; simp [byteAt, List.getElem?_take, show 0 < v4TotalLength w by omega]
    unfold header4; unfold v4HeaderLen at hhl_le
    rw [hihl_d, datagram4, List.take_take, Nat.min_eq_left hhl_le]
  have htos_w : v4Tos (datagram4 w) = v4Tos w := by
    unfold v4Tos datagram4; simp [byteAt, List.getElem?_take, show 1 < v4TotalLength w by omega]
  have hpay_w : slice (datagram4 w) (v4HeaderLen w) (v4TotalLength w - v4HeaderLen w) = payload4 w := by
    unfold datagram4 payload4 slice v4HeaderLen
    unfold v4HeaderLen at hhl_le
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hopt_w : passedOptions4 (datagram4 w) = passedOptions4 w := by
    unfold passedOptions4; rw [hhdr_w]
  have hhl_u32 : (UScalar.cast .U32 h.header_len : U32).val = v4HeaderLen w := by
    rw [UScalar.cast_val_eq, hhl]; exact Nat.mod_eq_of_lt (by
      unfold v4HeaderLen; have : v4Ihl w < 16 := by unfold v4Ihl; omega
      change v4Ihl w * 4 < 4294967296; omega)
  have htl_u32 : (UScalar.cast .U32 h.total_len : U32).val = v4TotalLength w := by
    rw [UScalar.cast_val_eq, htl]; exact Nat.mod_eq_of_lt (by
      have := IpLayerWire.beNat_lt w 2 2; unfold v4TotalLength be16
      change beNat w 2 2 < 4294967296; omega)
  obtain ⟨mr, hmr, hmr_eq⟩ : ∃ mr, v4.may_report4 h.source cast link = ok mr ∧
      mr = mayReport4 (hostOf c e4 e6 g4 g6) w (castOf link) := by
    unfold v4.may_report4
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have hsrc_nb : source4 w = natBytes 4 h.source.val := by
      have h4 : (source4 w).length = 4 := by simp [source4, slice]; omega
      rw [← natBytes_addr4 (source4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (source4 w) 0 4 = h.source.val := by
        rw [hsrc]; unfold source4 v4Src be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.source)]
    have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
      have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
      rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
        rw [hdst]; unfold destination4 v4Dst be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
    have hsh : singleHost4 (hostOf c e4 e6 g4 g6) (source4 w) = (s24 != 0#u32) := by
      have hvs := haddr.2.1
      unfold validSource4 at hvs
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvs
      unfold singleHost4
      simp only [hvs.1.1.1.1, hvs.1.1.1.2, hvs.1.1.2, hvs.1.2, hvs.2, Bool.not_false, Bool.and_true]
      rw [hsrc_nb]
      have hb0 : byteAt (natBytes 4 h.source.val) 0 = h.source.val / 2 ^ 24 := by
        have := u32_lt h.source; simp [natBytes, byteAt]; omega
      rw [hb0, ← hs24v]
      by_cases hz : s24 = 0#u32
      · subst hz; decide
      · have hnz : s24.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq (by rw [h0]; rfl))
        have h1 : (s24.val != 0) = true := bne_iff_ne.mpr hnz
        have h2 : (s24 != 0#u32) = true := bne_iff_ne.mpr hz
        rw [h1, h2]
    have hmay_eq : mayReport4 (hostOf c e4 e6 g4 g6) w (castOf link) =
        (!(broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val)) &&
         !(multicast4 (natBytes 4 h.destination.val)) &&
         (castOf link != .broadcast) && (s24 != 0#u32)) := by
      unfold mayReport4
      rw [hsh, hdst_nb, show (v4Protocol w == 1) = false by simpa using hp1,
        show (v4FragmentOffset w == 0) = true by simpa using hwh.2]
      simp [Bool.and_assoc]
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Ours =>
      obtain ⟨_, hloc, hnl⟩ := hours.mp rfl
      obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
      have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
      have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
      cases link with
      | Unicast => exact ⟨s24 != 0#u32, by simp [hs24], by rw [hmay_eq, hbf, hmf]; rfl⟩
      | Multicast => exact ⟨s24 != 0#u32, by simp [hs24], by rw [hmay_eq, hbf, hmf]; rfl⟩
      | Broadcast => exact absurd rfl hnl
    | Broadcast =>
      obtain ⟨_, hbi, _⟩ := hbc.mp rfl
      have hbt : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = true :=
        (broadcastTo4_hostOf_iff c e4 e6 g4 g6 h.destination).mpr hbi
      cases link <;> exact ⟨false, by simp [hs24], by simp [hmay_eq, hbt]⟩
    | Multicast =>
      have hmt : multicast4 (natBytes 4 h.destination.val) = true := by
        have hd_dest := haddr.1
        rw [hdst_nb, destined4_hostOf_iff c e4 e6 g4 g6 hok] at hd_dest
        have hnl : ¬ IsLocal4 e4 h.destination := by
          intro hl; by_cases hlb : link = .Broadcast
          · have hlt := local4_facts c e4 e6 g4 g6 hok h.destination hl
            have := haddr.2.2 (by rw [hlb]; rfl)
            rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes] at this
            rcases this with h1 | h2
            · exact hlt.1 h1
            · omega
          · have := hours.mpr ⟨haddr, hl, hlb⟩; cases this
        have hnb : ¬ IsBcast4 e4 h.destination := by
          intro hb; have := hbc.mpr ⟨haddr, hb, hnl⟩; cases this
        rcases hd_dest.2 with hl | hb | hm
        · exact absurd hl hnl
        · exact absurd hb hnb
        · rw [multicast4_natBytes]; exact hgroup4_mc h.destination hm
      cases link <;> exact ⟨false, by simp [hs24], by simp [hmay_eq, hmt]⟩
  obtain ⟨sp, hsp, hspec_ok⟩ : ∃ sp, v4.specific mem host (match cast with | .Ours => true | _ => false) = ok sp ∧
      SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) (specOf (destination4 w) sp) := by
    have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
      have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
      rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
        rw [hdst]; unfold destination4 v4Dst be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
    unfold v4.specific
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Ours =>
      obtain ⟨_, hloc, _⟩ := hours.mp rfl
      obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
      refine ⟨.Destination, by simp, ?_⟩
      unfold SpecDest specOf
      rw [hdst_nb]
      have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
      have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hbf, hmf, Bool.or_self]
    | Broadcast | Multicast =>
      have hbm : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = true := by
        rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
        first
        | exact Or.inl (hbc.mp rfl).2.1
        | (have hd_dest := haddr.1
           rw [hdst_nb, destined4_hostOf_iff c e4 e6 g4 g6 hok] at hd_dest
           have hnl : ¬ IsLocal4 e4 h.destination := by
             intro hl; by_cases hlb : link = .Broadcast
             · have hlt := local4_facts c e4 e6 g4 g6 hok h.destination hl
               have := haddr.2.2 (by rw [hlb]; rfl)
               rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes] at this
               rcases this with h1 | h2 <;> [exact hlt.1 h1; omega]
             · have := hours.mpr ⟨haddr, hl, hlb⟩; cases this
           have hnb : ¬ IsBcast4 e4 h.destination := by
             intro hb; have := hbc.mpr ⟨haddr, hb, hnl⟩; cases this
           rcases hd_dest.2 with hl | hb | hm
           · exact absurd hl hnl
           · exact absurd hb hnb
           · right; exact hgroup4_mc h.destination hm)
      by_cases hlen0 : host.v4_len > 0#usize
      · simp only [Bool.false_eq_true, ↓reduceIte, hlen0, hs4, bind_ok]
        have h0lt : 0 < s4.length := by scalar_tac
        obtain ⟨e0, he0, he0v⟩ := ok_of_spec (Slice.index_usize_spec s4 0#usize h0lt)
        rw [he0, bind_ok, lift, bind_ok]
        refine ⟨.Own4 (core.num.U32.to_be_bytes e0.address), rfl, ?_⟩
        unfold SpecDest specOf
        simp only [Bool.false_eq_true, ↓reduceIte, hbm, u32_to_be_bytes_wire]
        refine ⟨fun a ha => ?_, (fun h => by cases h)⟩
        injection ha with ha; subst ha
        rw [local4_hostOf_iff]
        refine ⟨e0, ?_, rfl⟩
        rw [← hs4eq]
        have h0t : 0 < (s4.val.take host.v4_len.val).length := by simp [Slice.length] at hs4le ⊢; scalar_tac
        have hmem := List.getElem_mem h0t
        simpa [he0v, getElem!_pos, List.getElem_take, h0lt] using hmem
      · simp only [Bool.false_eq_true, ↓reduceIte, hlen0]
        refine ⟨.Unknown, rfl, ?_⟩
        unfold SpecDest specOf
        simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        refine ⟨(fun _ h => by cases h), fun _ a => ?_⟩
        have he4_nil : e4 = [] := by
          have hz : host.v4_len.val = 0 := by scalar_tac
          rw [← hs4eq, hz]; simp
        simp [hostOf, RfcFormIpReading.ipHostOf, he4_nil]
  let isBc : Bool := match cast with | .Broadcast => true | _ => false
  have hdir_eq : ((hostOf c e4 e6 g4 g6).broadcast4 (destination4 w) || zero4 (destination4 w)) =
      (isBc && (h.destination != core.num.U32.MAX)) := by
    have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
      have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
      rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
        rw [hdst]; unfold destination4 v4Dst be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
    have hmax : core.num.U32.MAX.val = 4294967295 := by decide
    rw [hdst_nb, Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true,
      broadcast4_hostOf_iff, zero4_natBytes]
    have hne_max : (h.destination != core.num.U32.MAX) = true ↔ h.destination.val ≠ 4294967295 := by
      simp only [bne_iff_ne]
      exact ⟨fun h e => h (UScalar.eq_of_val_eq (by rw [e, hmax])), fun h e => h (by rw [e, hmax])⟩
    rw [hne_max]
    dsimp only [isBc]
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Ours =>
      obtain ⟨_, hloc, _⟩ := hours.mp rfl
      obtain ⟨hnb, _, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
      simp only [Bool.false_eq_true, false_and, iff_false, not_or]
      exact ⟨fun h => hnb (Or.inr (Or.inr h)), fun h => hnb (Or.inr (Or.inl h))⟩
    | Broadcast =>
      obtain ⟨_, hbi, _⟩ := hbc.mp rfl
      simp only [true_and]
      constructor
      · rintro (⟨e, he, hp, hd⟩ | h0)
        · intro hm; exact hdir_nm e he hp (hd.trans hm)
        · omega
      · intro hnm
        rcases hbi with h1 | h2 | h3
        · exact absurd h1 hnm
        · exact Or.inr h2
        · exact Or.inl h3
    | Multicast =>
      have hnb : ¬ IsBcast4 e4 h.destination := by
        intro hb; have hnl : ¬ IsLocal4 e4 h.destination := by
          intro hl; exact (local4_facts c e4 e6 g4 g6 hok h.destination hl).1 hb
        have := hbc.mpr ⟨haddr, hb, hnl⟩; cases this
      simp only [Bool.false_eq_true, false_and, iff_false, not_or]
      exact ⟨fun h => hnb (Or.inr (Or.inr h)), fun h => hnb (Or.inr (Or.inl h))⟩
  have hsdb : (hostOf c e4 e6 g4 g6).broadcast4 (source4 w) = false := by
    have hvs := haddr.2.1
    unfold validSource4 at hvs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvs
    exact hvs.1.1.1.2
  have hifaces : InterfaceAddresses (hostOf c e4 e6 g4 g6) false (e4.map (fun e => natBytes 4 e.address.val)) := by
    intro a; simp only [Bool.false_eq_true, ↓reduceIte, hostOf_local4, List.any_eq_true, List.mem_map, beq_iff_eq]
    exact ⟨fun ⟨e, he, ha⟩ => ⟨e, he, ha.symm⟩, fun ⟨e, he, ha⟩ => ⟨e, he, ha.symm⟩⟩
  let dg : fictionet_interface_datagrams.Datagram (Slice U8) :=
    { packet := pkt, start := UScalar.cast .U32 h.header_len, «end» := UScalar.cast .U32 h.total_len,
      specific := sp, link := link, reply_allowed := mr,
      directed_broadcast := (isBc && (h.destination != core.num.U32.MAX)),
      source_directed_broadcast := false, from_outside := true, source_anycast := false }
  refine ⟨dg, ?_, specOf (destination4 w) sp, e4.map (fun e => natBytes 4 e.address.val), hspec_ok, hifaces, ?_⟩
  · unfold v4.datagram
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Ours | Broadcast | Multicast =>
      simp only [bind_ok, lift, hsp, hmr, dg, isBc]
  · unfold ReadDatagram4 received4; simp only [dg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_, trivial, trivial⟩
    · rw [hpkt, hsrc_w]
    · rw [hpkt, hdst_w]
    · rw [hpkt, hdst_w]
    · rw [hpkt, hhl_u32, htl_u32, hpay_w]
    · rw [hpkt, hopt_w]
    · rw [hpkt, htos_w]
    · exact hmr_eq.symm
    · exact hdir_eq
    · exact hsdb

/-! ## `v4.message_of` and `v4.quoted` -/

private theorem errorQuote4_icmp4Message_ne (m : Bytes)
    (h3 : byteAt m 0 ≠ 3) (h11 : byteAt m 0 ≠ 11) (h12 : byteAt m 0 ≠ 12) :
    errorQuote4 (icmp4Message m) = none := by
  unfold icmp4Message errorQuote4
  generalize byteAt m 0 = t at h3 h11 h12 ⊢
  match t with
  | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 13 | 14 | 15 | 16 | _ + 17 => rfl
  | 3 => exact absurd rfl h3
  | 11 => exact absurd rfl h11
  | 12 => exact absurd rfl h12

private theorem icmp4Meaning_cases (m : Bytes) (x : Icmp4Message) (h : icmp4Meaning m = some x) :
    4 ≤ m.length ∧
    match x with
    | .echoReply c .. => 8 ≤ m.length ∧ byteAt m 0 = 0 ∧ c.toNat = byteAt m 1
    | .destinationUnreachable c _ q => 8 ≤ m.length ∧ byteAt m 0 = 3 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .sourceQuench c q => 8 ≤ m.length ∧ byteAt m 0 = 4 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .redirect c g q => 8 ≤ m.length ∧ byteAt m 0 = 5 ∧ c.toNat = byteAt m 1 ∧ g = BitVec.ofNat 32 (be32 m 4) ∧ q = m.drop 8
    | .echo c .. => 8 ≤ m.length ∧ byteAt m 0 = 8 ∧ c.toNat = byteAt m 1
    | .timeExceeded c q => 8 ≤ m.length ∧ byteAt m 0 = 11 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .parameterProblem c _ q => 8 ≤ m.length ∧ byteAt m 0 = 12 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .timestamp .. => 8 ≤ m.length ∧ byteAt m 0 = 13
    | .timestampReply .. => 8 ≤ m.length ∧ byteAt m 0 = 14
    | .informationRequest .. => 8 ≤ m.length ∧ byteAt m 0 = 15
    | .informationReply .. => 8 ≤ m.length ∧ byteAt m 0 = 16
    | .unknown ty .. => ty.toNat = byteAt m 0 ∧ byteAt m 0 ≠ 0 ∧ byteAt m 0 ≠ 3 ∧ byteAt m 0 ≠ 4 ∧
        byteAt m 0 ≠ 5 ∧ byteAt m 0 ≠ 8 ∧ byteAt m 0 ≠ 11 ∧ byteAt m 0 ≠ 12 ∧ byteAt m 0 ≠ 13 ∧
        byteAt m 0 ≠ 14 ∧ byteAt m 0 ≠ 15 ∧ byteAt m 0 ≠ 16 := by
  have hmin4 : 4 ≤ icmp4MinLength (icmpType m) := by
    unfold icmp4MinLength; split <;> [omega; split <;> omega]
  unfold icmp4Meaning at h
  by_cases hlt : m.length < icmp4MinLength (icmpType m)
  · simp [hlt] at h
  simp only [hlt, ↓reduceIte] at h
  have hge_min : icmp4MinLength (icmpType m) ≤ m.length := by omega
  refine ⟨by omega, ?_⟩
  have hcode : (BitVec.ofNat 8 (icmpCode m)).toNat = byteAt m 1 := by
    unfold icmpCode; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Ipv4Decode.byteAt_lt m 1)]
  have htype_b : (BitVec.ofNat 8 (icmpType m)).toNat = byteAt m 0 := by
    unfold icmpType; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Ipv4Decode.byteAt_lt m 0)]
  unfold icmpType at h hge_min
  by_cases h0 : byteAt m 0 = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h0] at hge_min; omega, h0, hcode⟩
  simp only [h0, ↓reduceIte] at h
  by_cases h3 : byteAt m 0 = 3
  · simp only [h3, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h3] at hge_min; omega, h3, hcode, rfl⟩
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : byteAt m 0 = 4
  · simp only [h4, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h4] at hge_min; omega, h4, hcode, rfl⟩
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : byteAt m 0 = 5
  · simp only [h5, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h5] at hge_min; omega, h5, hcode, rfl, rfl⟩
  simp only [h5, ↓reduceIte] at h
  by_cases h8 : byteAt m 0 = 8
  · simp only [h8, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h8] at hge_min; omega, h8, hcode⟩
  simp only [h8, ↓reduceIte] at h
  by_cases h11 : byteAt m 0 = 11
  · simp only [h11, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h11] at hge_min; omega, h11, hcode, rfl⟩
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : byteAt m 0 = 12
  · simp only [h12, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h12] at hge_min; omega, h12, hcode, rfl⟩
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : byteAt m 0 = 13
  · simp only [h13, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h13] at hge_min; omega, h13⟩
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : byteAt m 0 = 14
  · simp only [h14, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h14] at hge_min; omega, h14⟩
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : byteAt m 0 = 15
  · simp only [h15, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h15] at hge_min; omega, h15⟩
  simp only [h15, ↓reduceIte] at h
  by_cases h16 : byteAt m 0 = 16
  · simp only [h16, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h16] at hge_min; omega, h16⟩
  simp only [h16, ↓reduceIte, Option.some.injEq] at h; cases h
  exact ⟨htype_b, h0, h3, h4, h5, h8, h11, h12, h13, h14, h15, h16⟩

private theorem quoted_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (h : fictionet_proto_ip.ipv4.Header) (arrived : v4.Arrived) (d : Slice U8)
    (w : List UInt8) (hw_eq : w = wire d.val)
    (hw : WellFormed4 w)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (httl : h.ttl.val = v4Ttl w) (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (h8 : 8 ≤ (payload4 w).length)
    (hcast_ne : arrived.cast ≠ .Not)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w (castOf arrived.link))
    (hours : arrived.cast = .Ours ↔
      Addressed4 (hostOf c e4 e6 g4 g6) w (castOf arrived.link) ∧ IsLocal4 e4 h.destination ∧ arrived.link ≠ .Broadcast)
    (hbc : arrived.cast = .Broadcast ↔
      Addressed4 (hostOf c e4 e6 g4 g6) w (castOf arrived.link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    v4.quoted mem host h arrived d ⦃ r =>
      let q := (payload4 w).drop 8
      match r with
      | none => ∀ pr, quotedProtocol q = some pr → pr = 1
      | some up =>
          ∃ pr spec te,
            quotedProtocol q = some pr ∧ pr ≠ 1 ∧
            SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec ∧
            (∃ pr8 : U8, pr8.val = pr ∧ up = .Upward (.Error pr8 te)) ∧
            ReadUp4 up (.upward (.error pr (error4 w spec q))) ⦄ := by
  have hgroup4_mc : ∀ x, IsGroup4 g4 x → x.val / 2 ^ 28 = 14 := by
    intro x hx; rcases hx with h1 | h2
    · omega
    · exact (hok.2.2.2.2.2.2.2.1 x h2).1
  have hdl : d.length = w.length := by rw [hw_eq, wire_length]
  have hhl_tl : v4HeaderLen w ≤ v4TotalLength w := hw.2.2.2.1
  have htl_d : v4TotalLength w ≤ w.length := hw.2.2.2.2.1
  have hpay_len : (payload4 w).length = v4TotalLength w - v4HeaderLen w := by
    unfold payload4 slice; simp; unfold v4HeaderLen at hhl_tl ⊢; omega
  have hhl8_le : h.header_len.val + 8 ≤ h.total_len.val := by omega
  have hhl60 : h.header_len.val ≤ 60 := by
    rw [hhl]; unfold v4HeaderLen; have : v4Ihl w < 16 := (by unfold v4Ihl; omega); omega
  unfold v4.quoted
  step as ⟨i8, hi8⟩
  obtain ⟨qs, hqs, hqs_eq, hqs_len⟩ := ok_of_spec (show
      core.slice.index.SliceIndexRangeUsizeSlice.index
        { start := i8, «end» := h.total_len } d ⦃ s =>
        s.val = d.val.slice i8.val h.total_len.val ∧
        s.length = h.total_len.val - i8.val ⦄ by
    step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
  rw [hqs, bind_ok]
  have hqs_w : wire qs.val = (payload4 w).drop 8 := by
    rw [hqs_eq, hw_eq, hi8, hhl, htl]
    unfold payload4 slice v4HeaderLen
    unfold v4HeaderLen at hhl_tl hhl
    simp only [List.slice, wire_take, wire_drop, List.drop_drop, List.drop_take]
    rw [← hw_eq]; congr 1
  have hqs_wlen : ((payload4 w).drop 8).length = qs.length := by rw [← hqs_w, wire_length]
  by_cases hlt20 : Slice.len qs < 20#usize
  · simp only [hlt20, ↓reduceIte, WP.spec_ok]
    intro pr hqp
    have hq20 : ((payload4 w).drop 8).length < 20 := by
      have : qs.length < 20 := by scalar_tac
      omega
    unfold quotedProtocol at hqp
    split_ifs at hqp with hc
    · omega
  simp only [hlt20, ↓reduceIte]
  have hq20 : 20 ≤ qs.length := by scalar_tac
  step with Slice.index_usize_spec qs 0#usize (by scalar_tac) as ⟨b0, hb0⟩
  have hb0_w : byteAt ((payload4 w).drop 8) 0 = b0.val := by
    rw [← hqs_w, byteAt_wire qs.val 0 (by simpa [Slice.length] using (by omega : 0 < qs.length)), hb0]
  step as ⟨ver, hver, _⟩
  have hver_w : ver.val = v4Version ((payload4 w).drop 8) := by
    rw [hver, Nat.shiftRight_eq_div_pow]; unfold v4Version; rw [hb0_w]
  simp only [lift, bind_ok]
  have hihl_w : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val = v4Ihl ((payload4 w).drop 8) := by
    rw [U8.cast_Usize_val_eq, UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]; unfold v4Ihl; rw [hb0_w]
  by_cases hbad_vh : ((ver != 4#u8) || (UScalar.cast .Usize (b0 &&& 15#u8) < 5#usize)) = true
  · simp only [hbad_vh, ↓reduceIte, WP.spec_ok]
    intro pr hqp
    unfold quotedProtocol at hqp
    split_ifs at hqp with hc
    · exfalso
      rw [Bool.or_eq_true] at hbad_vh
      rcases hbad_vh with hv | hi
      · have hne : ver.val ≠ 4 := by
          intro he; have : ver = 4#u8 := UScalar.eq_of_val_eq he; simp [this] at hv
        exact hne (hver_w.trans hc.2.1)
      · have hlt5 : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 5 := by scalar_tac
        rw [hihl_w] at hlt5; omega
  simp only [hbad_vh, Bool.false_eq_true, ↓reduceIte]
  rw [Bool.or_eq_true, not_or] at hbad_vh
  have hv4_q : v4Version ((payload4 w).drop 8) = 4 := by
    have : ver = 4#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hbad_vh.1)
    rw [← hver_w, this]; rfl
  have hihl5_q : 5 ≤ v4Ihl ((payload4 w).drop 8) := by
    have : ¬ (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 5 := by
      intro hlt; exact hbad_vh.2 (by scalar_tac)
    rw [← hihl_w]; omega
  step with Slice.index_usize_spec qs 9#usize (by scalar_tac) as ⟨proto, hproto⟩
  have hproto_w : v4Protocol ((payload4 w).drop 8) = proto.val := by
    unfold v4Protocol
    rw [← hqs_w, byteAt_wire qs.val 9 (by simpa [Slice.length] using (by omega : 9 < qs.length)), hproto]
  have hqp : quotedProtocol ((payload4 w).drop 8) = some proto.val := by
    unfold quotedProtocol
    have hc : ((payload4 w).drop 8).length ≥ 20 ∧ v4Version ((payload4 w).drop 8) = 4 ∧
        v4Ihl ((payload4 w).drop 8) ≥ 5 := ⟨by omega, hv4_q, hihl5_q⟩
    simp only [hc, and_self, ↓reduceIte, hproto_w]
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  by_cases hp1 : proto = v4.ICMP
  · simp only [hp1, ↓reduceIte, WP.spec_ok]
    intro pr hqp'
    rw [hqp] at hqp'; injection hqp' with hpr
    rw [← hpr, hp1, hicmp_n]; rfl
  simp only [hp1, ↓reduceIte]
  have hp1_ne : proto.val ≠ 1 := fun he => hp1 (UScalar.eq_of_val_eq (by rw [he, hicmp_n]; rfl))
  have hihl_lt16 : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 16 := by
    rw [hihl_w]; unfold v4Ihl; have := Ipv4Decode.byteAt_lt ((payload4 w).drop 8) 0; omega
  obtain ⟨raw_hdr, hraw_op, hraw_v⟩ := ok_of_spec (Usize.mul_spec (x := UScalar.cast .Usize (b0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  rw [hraw_op, bind_ok]
  have hraw_eq : raw_hdr.val = v4Ihl ((payload4 w).drop 8) * 4 := by
    rw [hraw_v, hihl_w]; rfl
  let hdrU : Usize := if raw_hdr < Slice.len qs then raw_hdr else Slice.len qs
  have hhdr_op : (if raw_hdr < Slice.len qs then ok raw_hdr else ok (Slice.len qs)) = ok hdrU := by
    dsimp only [hdrU]; split_ifs <;> rfl
  have hhdr_v : hdrU.val = min (v4Ihl ((payload4 w).drop 8) * 4) ((payload4 w).drop 8).length := by
    dsimp only [hdrU]; split_ifs with hlt
    · have : raw_hdr.val < qs.length := by scalar_tac
      omega
    · have : qs.length ≤ raw_hdr.val := by scalar_tac
      have hlen_qs : (Slice.len qs).val = qs.length := rfl
      omega
  rw [hhdr_op, bind_ok]
  have h20 : 20 ≤ w.length := hw.1
  have hhl_ge20 : 20 ≤ h.header_len.val := by
    rw [hhl]; unfold v4HeaderLen; have := hw.2.2.1; omega
  have htl_lt : h.total_len.val < 65536 := by
    rw [htl]; unfold v4TotalLength be16; exact beNat_lt w 2 2
  have hi2_le : i8.val + hdrU.val ≤ h.total_len.val := by omega
  obtain ⟨hs_pkt, hpkt_op, hpkt_eq, hpkt_len⟩ := ok_of_spec (show
      core.slice.index.SliceIndexRangeToUsizeSlice.index
        { «end» := h.total_len } d ⦃ s => s.val = d.val.slice 0 h.total_len.val ∧ s.length = h.total_len.val ⦄ by
    step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
  obtain ⟨i2, hi2_op, hi2_v⟩ := ok_of_spec (Usize.add_spec (x := i8) (y := hdrU) (by scalar_tac))
  have hcast_u32 : ∀ (u : Usize), u.val < 65536 → (UScalar.cast .U32 u : U32).val = u.val := by
    intro u hu
    rw [UScalar.cast_val_eq]
    have : (65536 : Nat) ≤ 2 ^ UScalarTy.U32.numBits := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hi1_v : (UScalar.cast .U32 h.header_len : U32).val = h.header_len.val := hcast_u32 h.header_len (by omega)
  have hi3_v : (UScalar.cast .U32 i2 : U32).val = i2.val := hcast_u32 i2 (by omega)
  have hi4_v : (UScalar.cast .U32 h.total_len : U32).val = h.total_len.val := hcast_u32 h.total_len htl_lt
  have hpkt_w : wire hs_pkt.val = w.take h.total_len.val := by
    rw [hpkt_eq, hw_eq]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, wire_take]
  have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
    have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
    rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
      rw [hdst]; unfold destination4 v4Dst be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
  obtain ⟨sp, hsp_eval, hsp_ok⟩ :
      ∃ sp : fictionet_interface_datagrams.Specific,
        (do
          let b ← match arrived.cast with | .Ours => ok true | _ => ok false
          v4.specific mem host b) = ok sp ∧
        SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) (specOf (destination4 w) sp) := by
    cases hcc : arrived.cast with
    | Not => exact absurd hcc hcast_ne
    | Ours =>
      obtain ⟨_, hloc, _⟩ := hours.mp hcc
      obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
      refine ⟨.Destination, by unfold v4.specific; simp, ?_⟩
      unfold SpecDest specOf
      rw [hdst_nb]
      have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
      have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
      simp [hbf, hmf]
    | Broadcast | Multicast =>
      have hbm : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = true := by
        rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
        first
        | exact Or.inl (hbc.mp hcc).2.1
        | (have hd_dest := haddr.1
           rw [hdst_nb, destined4_hostOf_iff c e4 e6 g4 g6 hok] at hd_dest
           have hnl : ¬ IsLocal4 e4 h.destination := by
             intro hl; by_cases hlb : arrived.link = .Broadcast
             · have hlt := local4_facts c e4 e6 g4 g6 hok h.destination hl
               have := haddr.2.2 (by rw [hlb]; rfl)
               rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes] at this
               rcases this with h1 | h2 <;> [exact hlt.1 h1; omega]
             · have := hours.mpr ⟨haddr, hl, hlb⟩; rw [hcc] at this; cases this
           have hnb : ¬ IsBcast4 e4 h.destination := by
             intro hb; have := hbc.mpr ⟨haddr, hb, hnl⟩; rw [hcc] at this; cases this
           rcases hd_dest.2 with hl | hb | hm
           · exact absurd hl hnl
           · exact absurd hb hnb
           · right; exact hgroup4_mc h.destination hm)
      by_cases hlen0 : host.v4_len > 0#usize
      · have h0lt : 0 < s4.length := by scalar_tac
        obtain ⟨e0, he0, he0v⟩ := ok_of_spec (Slice.index_usize_spec s4 0#usize h0lt)
        refine ⟨.Own4 (core.num.U32.to_be_bytes e0.address),
          by unfold v4.specific; simp [hlen0, hs4, he0, lift], ?_⟩
        unfold SpecDest specOf
        simp only [Bool.false_eq_true, ↓reduceIte, hbm, u32_to_be_bytes_wire]
        refine ⟨fun a ha => ?_, fun h => by cases h⟩
        injection ha with ha; subst ha
        rw [local4_hostOf_iff]
        refine ⟨e0, ?_, rfl⟩
        rw [← hs4eq]
        have h0t : 0 < (s4.val.take host.v4_len.val).length := by simp [Slice.length] at hs4le ⊢; scalar_tac
        have hmem := List.getElem_mem h0t
        simpa [he0v, getElem!_pos, List.getElem_take, h0lt] using hmem
      · refine ⟨.Unknown, by unfold v4.specific; simp [hlen0], ?_⟩
        unfold SpecDest specOf
        simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        refine ⟨(fun _ h => by cases h), fun _ a => ?_⟩
        have he4_nil : e4 = [] := by
          have hz : host.v4_len.val = 0 := by scalar_tac
          rw [← hs4eq, hz]; simp
        simp [hostOf, RfcFormIpReading.ipHostOf, he4_nil]
  have hsrc_w' : source4 (wire hs_pkt.val) = source4 w := by
    rw [hpkt_w]; unfold source4 slice; rw [List.drop_take, List.take_take]; congr 1; omega
  have hdst_w' : destination4 (wire hs_pkt.val) = destination4 w := by
    rw [hpkt_w]; unfold destination4 slice; rw [List.drop_take, List.take_take]; congr 1; omega
  have hb0_w' : byteAt (wire hs_pkt.val) 0 / 16 = 4 := by
    rw [hpkt_w]; unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]; exact hw.2.1
  have hhdr_w' : slice (wire hs_pkt.val) 0 h.header_len.val = header4 w := by
    rw [hpkt_w]; unfold header4 slice; rw [List.drop_zero, List.take_take, hhl]
    unfold v4HeaderLen at hhl_tl ⊢; congr 1; omega
  have hpay_w' : slice (wire hs_pkt.val) h.header_len.val (h.total_len.val - h.header_len.val) = payload4 w := by
    rw [hpkt_w]; unfold payload4 slice; rw [List.drop_take, List.take_take, hhl, htl]
    unfold v4HeaderLen at hhl_tl ⊢; congr 1; omega
  have hpkt_wlen : (wire hs_pkt.val).length = h.total_len.val := by rw [wire_length]; exact hpkt_len
  have hpay_drop : (wire hs_pkt.val).drop h.header_len.val = payload4 w := by
    rw [← hpay_w']; unfold slice; rw [List.take_of_length_le (by rw [List.length_drop, hpkt_wlen])]
  have hoh_w' : slice (wire hs_pkt.val) (h.header_len.val + 8) (i2.val - (h.header_len.val + 8)) =
      ((payload4 w).drop 8).take (v4Ihl ((payload4 w).drop 8) * 4) := by
    have hlen_sub : i2.val - (h.header_len.val + 8) = min (v4Ihl ((payload4 w).drop 8) * 4) ((payload4 w).drop 8).length := by
      rw [hi2_v, hi8, hhdr_v]; omega
    unfold slice
    rw [hlen_sub, ← List.drop_drop, hpay_drop]
    by_cases hle : v4Ihl ((payload4 w).drop 8) * 4 ≤ ((payload4 w).drop 8).length
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (le_refl _), List.take_of_length_le (by omega)]
  have hqd_w' : slice (wire hs_pkt.val) i2.val (h.total_len.val - i2.val) =
      ((payload4 w).drop 8).drop (v4Ihl ((payload4 w).drop 8) * 4) := by
    have hi2_eq : i2.val = h.header_len.val + 8 + min (v4Ihl ((payload4 w).drop 8) * 4) ((payload4 w).drop 8).length := by
      rw [hi2_v, hi8, hhdr_v]
    unfold slice
    rw [List.take_of_length_le (by rw [List.length_drop, hpkt_wlen]), hi2_eq, ← List.drop_drop, ← List.drop_drop, hpay_drop]
    by_cases hle : v4Ihl ((payload4 w).drop 8) * 4 ≤ ((payload4 w).drop 8).length
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega), List.drop_of_length_le (le_refl _), List.drop_of_length_le (by omega)]
  have hfinish : ∀ sp' : fictionet_interface_datagrams.Specific, sp' = sp →
      let te : fictionet_interface_datagrams.Errored (Slice U8) :=
        { packet := hs_pkt,
          start := UScalar.cast .U32 h.header_len,
          upper := UScalar.cast .U32 i2,
          «end» := UScalar.cast .U32 h.total_len,
          protocol := proto,
          hop_limit := h.ttl,
          fragment_header := false,
          specific := sp' }
      let up : fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)) :=
        .Upward (.Error proto te)
      (∃ pr spec te',
        quotedProtocol ((payload4 w).drop 8) = some pr ∧ pr ≠ 1 ∧
        SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec ∧
        (∃ pr8 : U8, pr8.val = pr ∧ up = .Upward (.Error pr8 te')) ∧
        ReadUp4 up (.upward (.error pr (error4 w spec ((payload4 w).drop 8))))) := by
    intro sp' hsp'
    subst hsp'
    refine ⟨proto.val, specOf (destination4 w) sp', _, hqp, hp1_ne, hsp_ok, ⟨proto, rfl, rfl⟩, rfl, ?_⟩
    unfold ReadError4 error4 control4
    dsimp only
    rw [hi1_v, hi3_v, hi4_v, hpkt_len, hsrc_w', hdst_w', hhdr_w', hpay_w', hoh_w', hqd_w']
    exact ⟨hhl_ge20, by omega, by omega, rfl, hb0_w', rfl, rfl, rfl, httl.symm, rfl,
      rfl, rfl, rfl, hproto_w, rfl, rfl, rfl⟩
  rw [hpkt_op, bind_ok]
  rw [hi2_op, bind_ok]
  cases hcc : arrived.cast with
  | Not => exact absurd hcc hcast_ne
  | Ours | Broadcast | Multicast =>
    rw [hcc] at hsp_eval; simp only [bind_ok] at hsp_eval
    simp only [bind_ok, hsp_eval, WP.spec_ok]
    exact hfinish sp rfl

/-! ## `v4.reply_target_forbidden`, `v4.on_arrival_net`, and `v4.handle_redirect` -/

private theorem reply_target_forbidden_loop_spec (len : Usize) (target : U32) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (bad : Bool), len.val - k.val ≤ n →
      v4.reply_target_forbidden_loop len target s k bad ⦃ b =>
        b = (bad || ((s.val.take len.val).drop k.val).any
          (fun e => decide (e.«prefix».val < 31 ∧ (directed e).toNat = target.val))) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k bad hk
    rw [v4.reply_target_forbidden_loop]
    have hge : ¬ (k < len) := by scalar_tac
    simp only [hge, Bool.false_and, ↓reduceIte, WP.spec_ok]
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hnil]
  | succ n ih =>
    intro k bad hk
    rw [v4.reply_target_forbidden_loop]
    cases bad with
    | true => simp [WP.spec_ok]
    | false =>
      by_cases hlt : k < len
      · simp only [hlt, Bool.not_false, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
        have hklt : k.val < s.length := by scalar_tac
        have hkl : k.val < (s.val.take len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
        have hdrop : (s.val.take len.val).drop k.val =
            s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
          rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
        step with Slice.index_usize_spec s k hklt as ⟨e, he⟩
        step with broadcast_of_spec e as ⟨ob, hob⟩
        cases ob with
        | none =>
          simp only [bind_ok]
          step as ⟨at1, hat1⟩
          apply WP.spec_mono (ih at1 false (by omega))
          intro b hb
          rw [hb, hdrop, List.any_cons, ← he, hat1]; simp [hob]
        | some b0 =>
          obtain ⟨hp, hbv⟩ := hob
          by_cases hbe : b0 = target
          · simp only [hbe, ↓reduceIte, bind_ok]
            step as ⟨at1, hat1⟩
            apply WP.spec_mono (ih at1 true (by omega))
            intro b hb
            have hdir : (directed e).toNat = target.val := by rw [← hbv, hbe]; rfl
            rw [hb, hdrop, List.any_cons, ← he, hat1]; simp [hp, hdir]
          · simp only [hbe, ↓reduceIte, bind_ok]
            step as ⟨at1, hat1⟩
            apply WP.spec_mono (ih at1 false (by omega))
            intro b hb
            have hdir : (directed e).toNat ≠ target.val := fun h =>
              hbe (UScalar.eq_of_val_eq (by change b0.bv.toNat = target.val; rw [hbv]; exact h))
            rw [hb, hdrop, List.any_cons, ← he, hat1]; simp [hp, hdir]
      · simp only [hlt, Bool.not_false, Bool.false_and, ↓reduceIte, WP.spec_ok]
        have hnil : (s.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hnil]

private theorem reply_target_forbidden_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (target : U32) :
    v4.reply_target_forbidden mem host target ⦃ b =>
      b = true ↔ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) target.bv ⦄ := by
  unfold v4.reply_target_forbidden
  step as ⟨i24, hi24, _⟩
  step as ⟨i28, hi28, _⟩
  have h24 : i24.val = target.val / 2 ^ 24 := by rw [hi24, Nat.shiftRight_eq_div_pow]
  have h28 : i28.val = target.val / 2 ^ 28 := by rw [hi28, Nat.shiftRight_eq_div_pow]
  have hlt32 := u32_lt target
  have hdir_iff : (e4.any fun e => decide (e.«prefix».val < 31 ∧ (directed e).toNat = target.val)) = true ↔
      (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast target.bv := by
    show _ ↔ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 target.val) = true
    rw [broadcast4_hostOf_iff, List.any_eq_true]
    simp only [decide_eq_true_eq]
  by_cases hhi : (((i24 = 0#u32) || (i24 = 127#u32)) || (i28 >= 14#u32)) = true
  · simp only [hhi, ↓reduceIte, WP.spec_ok, true_iff]
    unfold v4ReplyTargetForbidden v4IsThisNetwork v4IsLoopback v4IsLimitedBroadcast v4IsMulticast v4IsClassE
    simp only [UScalar.bv_toNat]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hhi
    rcases hhi with (h0 | h127) | h14
    · left; have : i24.val = 0 := by rw [h0]; rfl
      omega
    · right; left; have : i24.val = 127 := by rw [h127]; rfl
      omega
    · have : 14 ≤ i28.val := by scalar_tac
      by_cases hm : target.val / 2 ^ 28 = 14
      · right; right; right; right; left; omega
      · by_cases hlim : target.val = 4294967295
        · right; right; left; exact hlim
        · right; right; right; right; right
          have : target.val / 2 ^ 28 < 16 := by omega
          exact ⟨by omega, hlim⟩
  · simp only [hhi, Bool.false_eq_true, ↓reduceIte, hs4, bind_ok]
    simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at hhi
    have hne0 : target.val / 2 ^ 24 ≠ 0 := fun h => hhi.1.1 (UScalar.eq_of_val_eq (by rw [h24, h]; rfl))
    have hne127 : target.val / 2 ^ 24 ≠ 127 := fun h => hhi.1.2 (UScalar.eq_of_val_eq (by rw [h24, h]; rfl))
    have hlt14 : target.val / 2 ^ 28 < 14 := by
      have : ¬ 14 ≤ i28.val := fun h => hhi.2 (by scalar_tac)
      omega
    have hloop := reply_target_forbidden_loop_spec host.v4_len target s4 hs4le host.v4_len.val 0#usize false (by simp)
    apply WP.spec_mono hloop
    intro b hb
    rw [hb, hs4eq, show (0#usize : Usize).val = 0 from rfl]; simp only [List.drop_zero, Bool.false_or, hdir_iff]
    constructor
    · intro h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · unfold v4ReplyTargetForbidden v4IsThisNetwork v4IsLoopback v4IsLimitedBroadcast v4IsMulticast v4IsClassE
      simp only [UScalar.bv_toNat]
      rintro (h | h | h | h | h | h)
      · omega
      · omega
      · omega
      · exact h
      · omega
      · omega

private theorem on_arrival_net_loop_spec (len : Usize) (gw : U32) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (hit : Bool), len.val - k.val ≤ n →
      v4.on_arrival_net_loop len gw s k hit ⦃ b =>
        b = (hit || ((s.val.take len.val).drop k.val).any
          (fun e => decide ((e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val)))) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hit hk
    rw [v4.on_arrival_net_loop]
    have hge : ¬ (k < len) := by scalar_tac
    simp only [hge, Bool.false_and, ↓reduceIte, WP.spec_ok]
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hnil]
  | succ n ih =>
    intro k hit hk
    rw [v4.on_arrival_net_loop]
    cases hit with
    | true => simp [WP.spec_ok]
    | false =>
      by_cases hlt : k < len
      · simp only [hlt, Bool.not_false, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
        have hklt : k.val < s.length := by scalar_tac
        have hkl : k.val < (s.val.take len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
        have hdrop : (s.val.take len.val).drop k.val =
            s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
          rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
        step with Slice.index_usize_spec s k hklt as ⟨e, he⟩
        step with mask4_spec e.«prefix» as ⟨m, hm⟩
        simp only [lift, bind_ok]
        have heq_iff : ((e.address &&& m) = (gw &&& m)) ↔
            (e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val) := by
          constructor
          · intro h; rw [← hm]; exact congrArg UScalar.bv h
          · intro h; exact UScalar.eq_of_val_eq (by show (e.address &&& m).bv.toNat = (gw &&& m).bv.toNat; simpa [UScalar.bv_and, hm] using congrArg BitVec.toNat h)
        let hit1 : Bool := decide ((e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val))
        have hite : (if (e.address &&& m) = (gw &&& m) then ok true else ok false) = ok hit1 := by
          by_cases h1 : (e.address &&& m) = (gw &&& m)
          · simp [h1, hit1, heq_iff.mp h1]
          · simp [h1, hit1, mt heq_iff.mpr h1]
        rw [hite, bind_ok]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 hit1 (by omega))
        intro b hb
        rw [hb, hdrop, List.any_cons, ← he, hat1]
        simp [hit1]
      · simp only [hlt, Bool.not_false, Bool.false_and, ↓reduceIte, WP.spec_ok]
        have hnil : (s.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hnil]

private theorem on_arrival_net_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (gw : U32) :
    v4.on_arrival_net mem host gw ⦃ b =>
      b = false → ¬ ∃ l, (hostOf c e4 e6 g4 g6).local4 l = true ∧
        sameNet4 (hostOf c e4 e6 g4 g6) l (natBytes 4 gw.val) = true ⦄ := by
  unfold v4.on_arrival_net
  rw [hs4, bind_ok]
  have hloop := on_arrival_net_loop_spec host.v4_len gw s4 hs4le host.v4_len.val 0#usize false (by simp)
  apply WP.spec_mono hloop
  intro b hb hbf
  rw [hb, hs4eq, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Bool.false_or] at hbf
  rintro ⟨l, hloc, hsame⟩
  rw [hostOf_local4, List.any_eq_true] at hloc
  obtain ⟨e, he, hle_eq⟩ := hloc
  simp only [beq_iff_eq] at hle_eq
  subst l
  unfold sameNet4 at hsame
  rw [hostOf_mask4] at hsame
  cases hf : e4.find? (fun x => natBytes 4 e.address.val == natBytes 4 x.address.val) with
  | none =>
    have := List.find?_eq_none.mp hf e he
    simp at this
  | some e' =>
    rw [hf] at hsame
    have he'_mem : e' ∈ e4 := List.mem_of_find?_eq_some hf
    have he'_eq : natBytes 4 e.address.val = natBytes 4 e'.address.val := by
      simpa [beq_iff_eq] using List.find?_some hf
    have haddr_eq : e.address = e'.address := UScalar.eq_of_val_eq
      (natBytes4_inj _ _ (u32_lt _) (u32_lt _) he'_eq)
    have hhit : e4.any (fun x => decide ((x.address.bv &&& maskOf x.«prefix».val) = (gw.bv &&& maskOf x.«prefix».val))) = true := by
      rw [List.any_eq_true]
      refine ⟨e', he'_mem, decide_eq_true ?_⟩
      simp only [beq_iff_eq] at hsame
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_and, UScalar.bv_toNat, UScalar.bv_toNat, ← haddr_eq]
      have hb1 : be32 (natBytes 4 gw.val) 0 = gw.val := by
        unfold be32; rw [beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt gw)
      have hb2 : be32 (natBytes 4 e.address.val) 0 = e.address.val := by
        unfold be32; rw [beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt e.address)
      rw [hb1, hb2] at hsame
      exact hsame.symm
    rw [hhit] at hbf; cases hbf

/-- Under `PathsInv c redir st`, `FirstHop` on any IPv4 `PathKey` is uniquely
determined by `hop4For c e4 redir`. -/
private theorem firstHop4_iff_hop4For (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (src dst : U32) (tos : U8) (hop : List UInt8) :
    FirstHop (hostOf c e4 e6 g4 g6) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
      ∃ y, hop4For c e4 redir src dst tos = some y ∧ hop = natBytes 4 y.val := by
  constructor
  · intro hfh
    have hdir_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
    obtain ⟨hfl, _, hrt, hred⟩ := hp
    cases hfh with
    | onLink hhere =>
      rw [hdir_eq] at hhere
      exact ⟨dst, by unfold hop4For; simp [hhere], rfl⟩
    | cached e hrem hfound _ =>
      rw [hdir_eq] at hrem
      have he_mem : e ∈ st.routes := List.mem_of_find?_eq_some hfound
      have he_key : e.key = ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ := by
        have := List.find?_some hfound
        simpa [HostPaths.route, beq_iff_eq] using this
      have hre := (hrt e he_mem).2 (by rw [he_key])
      unfold hop4For; simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      cases hro : redir with
      | none =>
        rcases hre with ⟨_, _, _, _, hc, _⟩ | ⟨hgnz, hgw⟩
        · rw [hro] at hc; cases hc
        · exact ⟨c.gateway4, by simp [hgnz], hgw⟩
      | some r4 =>
        rcases r4 with ⟨rs, rd, rt, rg⟩
        by_cases hm : rs = src ∧ rd = dst ∧ rt = tos
        · obtain ⟨rfl, rfl, rfl⟩ := hm
          have hfr := hred rs rd rt rg hro
          rw [hfr.2] at hfound; injection hfound with heq; subst heq
          exact ⟨rg, by simp, rfl⟩
        · rcases hre with ⟨rs', rd', rt', rg', hsome, hkeq, _⟩ | ⟨hgnz, hgw⟩
          · rw [hro] at hsome; injection hsome with htuple
            have hrs : rs' = rs := (congrArg Prod.fst htuple).symm
            have hrd : rd' = rd := (congrArg (fun x => x.2.1) htuple).symm
            have hrt' : rt' = rt := (congrArg (fun x => x.2.2.1) htuple).symm
            subst hrs; subst hrd; subst hrt'
            rw [he_key] at hkeq; injection hkeq with _ hsk hdk htk
            exfalso; apply hm
            exact ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hsk.symm),
              UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hdk.symm),
              UScalar.eq_of_val_eq htk.symm⟩
          · exact ⟨c.gateway4, by simp [hm, hgnz], hgw⟩
    | byDefault _ hrem hno hlist _ =>
      rw [hdir_eq] at hrem
      have hnotrep : ∀ x, ¬ Replaceable (hostOf c e4 e6 g4 g6) st false x := by
        intro x hr; unfold Replaceable at hr; rw [hfl] at hr; exact List.not_mem_nil hr.2.1
      have hdg : c.gateway4 ≠ 0#u32 ∧ hop = natBytes 4 c.gateway4.val := by
        unfold defaultGateways hostOf RfcFormIpReading.ipHostOf at hlist
        dsimp only at hlist
        by_cases hg0 : c.gateway4 = 0#u32
        · simp [hg0] at hlist
        · simp only [Bool.false_eq_true, ↓reduceIte, hg0, List.mem_singleton] at hlist
          exact ⟨hg0, hlist⟩
      unfold hop4For; simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      cases hro : redir with
      | none => exact ⟨c.gateway4, by simp [hdg.1], hdg.2⟩
      | some r4 =>
        rcases r4 with ⟨rs, rd, rt, rg⟩
        by_cases hm : rs = src ∧ rd = dst ∧ rt = tos
        · obtain ⟨rfl, rfl, rfl⟩ := hm
          have hfr := hred rs rd rt rg hro
          exact absurd (hno _ hfr.2) (hnotrep _)
        · exact ⟨c.gateway4, by simp [hm, hdg.1], hdg.2⟩
  · rintro ⟨y, hy, rfl⟩
    have := firstHop4_of_hop4For c e4 e6 g4 g6 redir st hp src dst tos
    rw [hy] at this
    exact this.1

/-! ## `v4.arrive` refinement -/

private theorem specDest_choice (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6) (w : List UInt8) (hw : 20 ≤ w.length) (link : StackBoundary.LinkCast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link) (d : Ipv4Datagram) (hdm : ipv4Meaning w = some d) :
    ∃ spec, SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec ∧
      ((∃ a, (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress a) →
        (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress (addr4 (spec.getD []))) ∧
      (let dstBM := v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
        (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst
       ¬ dstBM ∧ ¬ v4IsThisNetwork d.header.dst → addr4 (spec.getD []) = d.header.dst) := by
  have hdl : (destination4 w).length = 4 := by simp [destination4, slice]; omega
  have hdst_d : d.header.dst = addr4 (destination4 w) := by
    unfold ipv4Meaning at hdm; dsimp only at hdm
    split at hdm
    · split at hdm
      · cases hdm
        unfold addr4 destination4
        rw [beNat_slice4]; rfl
      · cases hdm
    · cases hdm
  by_cases hbm : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = true
  · cases he4 : e4 with
    | nil =>
      rw [he4] at hbm
      refine ⟨none, ?_, ?_, ?_⟩
      · unfold SpecDest; simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        exact ⟨(fun _ h => by cases h), fun _ a => by simp [hostOf, RfcFormIpReading.ipHostOf]⟩
      · rintro ⟨a, ha⟩
        exfalso; simp [hostAddresses, hostOf, RfcFormIpReading.ipHostOf] at ha
      · dsimp only; intro ⟨hnbm, _⟩
        exfalso; apply hnbm
        rw [hdst_d]
        simp only [Bool.or_eq_true, broadcastTo4] at hbm
        have hnat := natBytes_addr4 (destination4 w) hdl
        rcases hbm with ((hlim | hzer) | hdir) | hmc
        · left; unfold v4IsLimitedBroadcast
          unfold limited4 at hlim; simp only [beq_iff_eq] at hlim
          have : addr4 (destination4 w) = BitVec.ofNat 32 4294967295 := by rw [hlim]; decide
          rw [this]; rfl
        · right; left; unfold v4IsZeroBroadcast
          unfold zero4 at hzer; simp only [beq_iff_eq] at hzer
          have : addr4 (destination4 w) = BitVec.ofNat 32 0 := by rw [hzer]; decide
          rw [this]; rfl
        · right; right; left
          show (hostOf c [] e6 g4 g6).broadcast4 (natBytes 4 (addr4 (destination4 w)).toNat) = true
          rw [hnat]; exact hdir
        · right; right; right; unfold v4IsMulticast
          unfold multicast4 at hmc; simp only [beq_iff_eq] at hmc
          have h0 : (addr4 (destination4 w)).toNat / 2 ^ 24 = byteAt (destination4 w) 0 := by
            have := congrArg (fun l => byteAt l 0) hnat
            rw [show byteAt (natBytes 4 (addr4 (destination4 w)).toNat) 0 = (addr4 (destination4 w)).toNat / 2 ^ 24 from by
              have hlt := (addr4 (destination4 w)).isLt; simp [natBytes, byteAt]; omega] at this
            exact this
          omega
    | cons e0 es =>
      rw [he4] at hbm
      refine ⟨some (natBytes 4 e0.address.val), ?_, ?_, ?_⟩
      · unfold SpecDest; simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        refine ⟨fun a ha => ?_, (fun h => by cases h)⟩
        injection ha with ha; subst ha
        rw [local4_hostOf_iff]; exact ⟨e0, List.mem_cons_self, rfl⟩
      · intro _
        show (hostOf c (e0 :: es) e6 g4 g6).local4 (natBytes 4 (addr4 (natBytes 4 e0.address.val)).toNat) = true
        rw [addr4_natBytes e0.address, UScalar.bv_toNat]
        rw [local4_hostOf_iff]; exact ⟨e0, List.mem_cons_self, rfl⟩
      · dsimp only; intro ⟨hnbm, _⟩
        exfalso; apply hnbm
        rw [hdst_d]
        simp only [Bool.or_eq_true, broadcastTo4] at hbm
        have hnat := natBytes_addr4 (destination4 w) hdl
        rcases hbm with ((hlim | hzer) | hdir) | hmc
        · left; unfold v4IsLimitedBroadcast
          unfold limited4 at hlim; simp only [beq_iff_eq] at hlim
          have : addr4 (destination4 w) = BitVec.ofNat 32 4294967295 := by rw [hlim]; decide
          rw [this]; rfl
        · right; left; unfold v4IsZeroBroadcast
          unfold zero4 at hzer; simp only [beq_iff_eq] at hzer
          have : addr4 (destination4 w) = BitVec.ofNat 32 0 := by rw [hzer]; decide
          rw [this]; rfl
        · right; right; left
          show (hostOf c (e0 :: es) e6 g4 g6).broadcast4 (natBytes 4 (addr4 (destination4 w)).toNat) = true
          rw [hnat]; exact hdir
        · right; right; right; unfold v4IsMulticast
          unfold multicast4 at hmc; simp only [beq_iff_eq] at hmc
          have h0 : (addr4 (destination4 w)).toNat / 2 ^ 24 = byteAt (destination4 w) 0 := by
            have := congrArg (fun l => byteAt l 0) hnat
            rw [show byteAt (natBytes 4 (addr4 (destination4 w)).toNat) 0 = (addr4 (destination4 w)).toNat / 2 ^ 24 from by
              have hlt := (addr4 (destination4 w)).isLt; simp [natBytes, byteAt]; omega] at this
            exact this
          omega
  · have hbm_f : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = false :=
      Bool.eq_false_iff.mpr hbm
    have hloc : (hostOf c e4 e6 g4 g6).local4 (destination4 w) = true := by
      have hd := haddr.1
      unfold destined4 at hd
      simp only [Bool.or_eq_false_iff] at hbm_f
      simp [hbm_f.1, hbm_f.2] at hd
      exact hd.2
    refine ⟨some (destination4 w), ?_, ?_, fun _ => hdst_d.symm⟩
    · unfold SpecDest; simp [hbm_f]
    · intro _
      show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 (addr4 (destination4 w)).toNat) = true
      rw [natBytes_addr4 _ hdl]; exact hloc

private theorem handle_redirect_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (sender : U32) (hsender : sender.val = v4Src w)
    (msg : Slice U8) (hmsg : wire msg.val = payload4 w)
    (h8 : 8 ≤ msg.length) (hcv : ChecksumVerifies (payload4 w))
    (ht5 : byteAt (payload4 w) 0 = 5) (t : Nat) :
    ∃ h', v4.handle_redirect mem s.host sender msg = ok h' ∧
      ((0 < s.host.icmp.len.val ∧ h' = s.host) ∨
       (∃ act st',
          Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act [] st' ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with paths := st' } ∧
          h'.limit.last = s.host.limit.last ∧
          h'.now = s.host.now)) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
    specDest_choice c e4 e6 g4 g6 hinv.cfgOk w hw.1 link haddr d_m hdm
  have hmlen : (payload4 w).length = msg.length := by rw [← hmsg, wire_length]
  have hbyte : ∀ i (hi : i < msg.length), byteAt (payload4 w) i = (msg.val[i]'(by simpa [Slice.length] using hi)).val := by
    intro i hi
    rw [← hmsg, byteAt_wire msg.val i (by simpa [Slice.length] using hi)]
  have hdm_src : d_m.header.src = addr4 (source4 w) := by
    obtain ⟨d', _, hdm', _, _, _, hsrc'⟩ := meaning4 w hw hclean.1
    have : d' = d_m := Option.some.inj (hdm'.symm.trans hdm)
    rw [← this, hsrc']
  have hsrc_nb : source4 w = natBytes 4 sender.val := by
    have h4 : (source4 w).length = 4 := by simp [source4, slice]; have := hw.1; omega
    rw [← natBytes_addr4 (source4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (source4 w) 0 4 = sender.val := by
      rw [hsender]; unfold source4 v4Src be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt sender)]
  have hdisc : ((∀ e, ¬ Icmp4HasError d_m.payload e) →
      ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act [] q.paths) →
      ∃ act st', Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act [] st' ∧
        IpInv mem c e4 e6 g4 g6 { s with host := s.host } { q with paths := st' } ∧
        s.host.limit.last = s.host.limit.last ∧ s.host.now = s.host.now := by
    intro hok_noerr
    by_cases herr : ∃ e, Icmp4HasError d_m.payload e
    · refine ⟨.discard, q.paths, ⟨fun _ => ⟨d_m, hdm, fun hno => False.elim (by obtain ⟨e, he⟩ := herr; exact hno e he),
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩, hinv, rfl, rfl⟩
    · push Not at herr
      obtain ⟨act, hans⟩ := hok_noerr (fun e => herr e)
      exact ⟨act, q.paths, hans, hinv, rfl, rfl⟩
  -- Helper to produce `Icmp4HasError` witness directly:
  have herr_disc : (∃ e, Icmp4HasError (payload4 w) e) →
      ∃ act st', Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act [] st' ∧
        IpInv mem c e4 e6 g4 g6 { s with host := s.host } { q with paths := st' } ∧
        s.host.limit.last = s.host.limit.last ∧ s.host.now = s.host.now := by
    intro ⟨e, he⟩
    refine ⟨.discard, q.paths, ⟨fun _ => ⟨d_m, hdm, fun hno => False.elim (hno e (by rw [hdm_pay]; exact he)),
      fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩, hinv, rfl, rfl⟩
  by_cases hicmp : s.host.icmp.len > 0#usize
  · refine ⟨s.host, by unfold v4.handle_redirect; simp [hicmp], Or.inl ⟨by scalar_tac, rfl⟩⟩
  have hicmp0 : s.host.icmp.len.val = 0 := by scalar_tac
  have howed_nil : q.owed = [] := List.eq_nil_of_length_eq_zero (by rw [hinv.owed.2.2.2.2.2.1, hicmp0])
  by_cases hlt28 : Slice.len msg < 28#usize
  · refine ⟨s.host, by unfold v4.handle_redirect; simp [hicmp, hlt28], Or.inr ?_⟩
    apply herr_disc
    refine ⟨.shortQuote, ?_⟩
    unfold Icmp4HasError icmpType; dsimp only
    have hlt28_m : msg.length < 28 := by scalar_tac
    have h8_p : 8 ≤ (payload4 w).length := by omega
    have hq_len : ((payload4 w).drop 8).length = msg.length - 8 := by rw [List.length_drop, hmlen]
    rw [ht5]
    refine ⟨by decide, h8_p, ?_⟩
    simp only [show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega,
      ↓reduceIte]
    rw [hq_len]; exact lt_of_lt_of_le (by omega) (le_max_left 20 _)
  have hge28 : 28 ≤ msg.length := by scalar_tac
  obtain ⟨code, hcode, hcodev⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
  have hcode_b : byteAt (payload4 w) 1 = code.val := by rw [hbyte 1 (by omega), hcodev]
  by_cases hcode3 : code > 3#u8
  · have hicmp0 : s.host.icmp.len = 0#usize := UScalar.eq_of_val_eq hicmp
    refine ⟨s.host, by unfold v4.handle_redirect; simp only [hicmp0, bne_self_eq_false, Bool.false_eq_true, hlt28, hcode, hcode3, ↓reduceIte, bind_ok], Or.inr ?_⟩
    have hcgt3 : 3 < code.val := by scalar_tac
    have hmean5_gt : icmp4Meaning d_m.payload = some (.redirect code.bv (BitVec.ofNat 32 (be32 (payload4 w) 4)) ((payload4 w).drop 8)) := by
      rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode
      rw [ht5, hcode_b]
      simp only [show ¬ (payload4 w).length < 8 by omega, ↓reduceIte, Option.some.injEq]
      have hc_bv : BitVec.ofNat 8 code.val = code.bv :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt code)]; rfl)
      rw [hc_bv]
    exact hdisc (fun hnoerr => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
      ⟨.redirect code.bv (BitVec.ofNat 32 (be32 (payload4 w) 4)) ((payload4 w).drop 8), spec_c, hmean5_gt, hspec_c, false, none, none, 0, 0,
        ⟨hown_c, hdst_c, hmean5_gt, Or.inr (Or.inr ⟨Or.inr (by simp; omega), rfl⟩)⟩, rfl, rfl⟩,
      fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
  have hcode_le3 : code.val ≤ 3 := by scalar_tac
  obtain ⟨g0, hg0, hg0v⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
  obtain ⟨g1, hg1, hg1v⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
  obtain ⟨g2, hg2, hg2v⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
  obtain ⟨g3, hg3, hg3v⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
  let gw : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [g0, g1, g2, g3])
  have hgw_val : gw.val = be32 (payload4 w) 4 := by
    have h1 := u32_from_be_bytes_val (Array.make 4#usize [g0, g1, g2, g3])
    change gw.val = _ at h1
    rw [h1, Array.make_val]; unfold be32 beNat
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega),
      hg0v, hg1v, hg2v, hg3v, byteAt, wire,
      List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      UInt8.toNat_ofBitVec, UScalar.bv_toNat]
  obtain ⟨qs, hqs, hqs_eq, hqs_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) msg { start := 8#usize } ⦃ sl =>
        sl.val = msg.val.drop 8 ∧ sl.length = msg.length - 8 ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hqs_w : wire qs.val = (payload4 w).drop 8 := by rw [hqs_eq, ← hmsg, wire_drop]
  have hqs_20 : 20 ≤ qs.length := by omega
  have hqs_byte : ∀ i (hi : i < qs.length), byteAt ((payload4 w).drop 8) i =
      (qs.val[i]'(by simpa [Slice.length] using hi)).val := by
    intro i hi
    rw [← hqs_w, byteAt_wire qs.val i (by simpa [Slice.length] using hi)]
  obtain ⟨qb0, hqb0, hqb0v⟩ := slice_idx_ok qs 0#usize 0 rfl (by omega)
  obtain ⟨qver, hqver, hqverv⟩ := ok_of_spec (show qb0 >>> 4#i32 ⦃ v => v.val = qb0.val >>> 4 ⦄ by
    step as ⟨v, hv, _⟩; exact hv)
  have hqver_w : qver.val = v4Version ((payload4 w).drop 8) := by
    rw [hqverv, Nat.shiftRight_eq_div_pow]; unfold v4Version; rw [hqs_byte 0 (by omega), hqb0v]
  have hqihl_w : (qb0 &&& 15#u8).val = v4Ihl ((payload4 w).drop 8) := by
    rw [UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    unfold v4Ihl; rw [hqs_byte 0 (by omega), hqb0v]
  have hqihl_lt16 : (UScalar.cast .Usize (qb0 &&& 15#u8) : Usize).val < 16 := by
    rw [U8.cast_Usize_val_eq, hqihl_w]; unfold v4Ihl; have := Ipv4Decode.byteAt_lt ((payload4 w).drop 8) 0; omega
  obtain ⟨qhl, hqhl, hqhlv⟩ := ok_of_spec (Usize.mul_spec (x := UScalar.cast .Usize (qb0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  have hqhl_w : qhl.val = v4HeaderLen ((payload4 w).drop 8) := by
    rw [hqhlv, U8.cast_Usize_val_eq, hqihl_w]; rfl
  have hq_len_w : ((payload4 w).drop 8).length = qs.length := by rw [← hqs_w, wire_length]
  have hmean5 : icmp4Meaning d_m.payload = some (.redirect code.bv gw.bv ((payload4 w).drop 8)) := by
    rw [hdm_pay]
    unfold icmp4Meaning icmp4MinLength icmpType icmpCode
    rw [ht5, hcode_b, ← hgw_val]
    have hge8_m : ¬ (payload4 w).length < 8 := by omega
    simp only [hge8_m, ↓reduceIte, Option.some.injEq]
    have hc_bv : BitVec.ofNat 8 code.val = code.bv :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt code)]; rfl)
    have hgw_bv : BitVec.ofNat 32 gw.val = gw.bv :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt gw)]; rfl)
    rw [hc_bv, hgw_bv]
  -- Helper step to unwrap `v4.handle_redirect` down to the quote check:
  have hpre_eq : v4.handle_redirect mem s.host sender msg =
      (if (((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)
       then ok s.host
       else do
         let b ← v4.on_arrival_net mem s.host gw
         if b then
           let q_tos ← Slice.index_usize qs 1#usize
           let i13 ← Slice.index_usize qs 12#usize
           let i14 ← Slice.index_usize qs 13#usize
           let i15 ← Slice.index_usize qs 14#usize
           let i16 ← Slice.index_usize qs 15#usize
           let q_src ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [i13, i14, i15, i16]))
           let i17 ← Slice.index_usize qs 16#usize
           let i18 ← Slice.index_usize qs 17#usize
           let i19 ← Slice.index_usize qs 18#usize
           let i20 ← Slice.index_usize qs 19#usize
           let q_dst ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [i17, i18, i19, i20]))
           let b1 ← Host.is_direct4 mem s.host q_src q_dst
           if b1 then ok s.host
           else
             let o ← Host.next_hop4_for_at mem s.host q_src q_dst q_tos s.host.now
             match o with
             | none => ok s.host
             | some hop =>
               if hop != sender then ok s.host
               else ok { s.host with
                 last4 := (0#u32, none), last4_until := core.num.U64.MAX,
                 redirect4_src := q_src, redirect4_dst := q_dst, redirect4_tos := q_tos,
                 redirect4_set := true, redirect4_gw := gw }
         else ok s.host) := by
    have hicmp0 : s.host.icmp.len = 0#usize := UScalar.eq_of_val_eq hicmp
    unfold v4.handle_redirect
    simp only [hicmp0, bne_self_eq_false, Bool.false_eq_true, hlt28, hcode, hcode3, hg0, hg1, hg2, hg3, hqs, hqb0, hqver, hqhl, lift, bind_ok, ↓reduceIte, gw]
  by_cases hbadq : ((((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)) = true
  · refine ⟨s.host, by rw [hpre_eq]; simp only [hbadq, ↓reduceIte], Or.inr ?_⟩
    simp only [Bool.or_eq_true] at hbadq
    rcases hbadq with ((h1 | h2) | h3) | h4
    · exfalso; have : qs.length < 20 := by scalar_tac
      omega
    · -- `qver ≠ 4` -> `quotedProtocol = none`!
      have hne4 : v4Version ((payload4 w).drop 8) ≠ 4 := fun h => by
        have : qver = 4#u8 := UScalar.eq_of_val_eq (by rw [hqver_w, h]; rfl)
        simp [this] at h2
      have hqp_none : quotedProtocol ((payload4 w).drop 8) = none := by unfold quotedProtocol; simp [hne4]
      exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
        ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
          ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inr ⟨Or.inl hqp_none, rfl⟩)⟩, rfl, rfl⟩,
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
    · -- `qihl < 5` -> `quotedProtocol = none`!
      have hlt5 : v4Ihl ((payload4 w).drop 8) < 5 := by
        have : (qb0 &&& 15#u8).val < 5 := by scalar_tac
        omega
      have hqp_none : quotedProtocol ((payload4 w).drop 8) = none := by
        unfold quotedProtocol; simp [show ¬ v4Ihl ((payload4 w).drop 8) ≥ 5 by omega]
      exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
        ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
          ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inr ⟨Or.inl hqp_none, rfl⟩)⟩, rfl, rfl⟩,
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
    · -- `qs.length < qhl` -> `Icmp4HasError .shortQuote`!
      apply herr_disc
      refine ⟨.shortQuote, ?_⟩
      unfold Icmp4HasError icmpType; dsimp only
      have hlt_hl : ((payload4 w).drop 8).length < v4HeaderLen ((payload4 w).drop 8) := by
        have : qs.length < qhl.val := by scalar_tac
        omega
      rw [ht5]
      refine ⟨by decide, by omega, ?_⟩
      simp only [show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega,
        ↓reduceIte]
      exact lt_of_lt_of_le hlt_hl (le_max_right 20 _)
  -- Valid quote header: `qs.length ≥ 20`, `qver = 4`, `qihl ≥ 5`, `qs.length ≥ qhl`!
  have hbadq_f : ((((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)) = false :=
    Bool.eq_false_iff.mpr hbadq
  simp only [Bool.or_eq_true, not_or] at hbadq
  have hv4_q : v4Version ((payload4 w).drop 8) = 4 := by
    have : qver = 4#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hbadq.1.1.2)
    rw [← hqver_w, this]; rfl
  have hihl5_q : 5 ≤ v4Ihl ((payload4 w).drop 8) := by
    have : ¬ (qb0 &&& 15#u8).val < 5 := fun h => hbadq.1.2 (by scalar_tac)
    omega
  have hqp_some : quotedProtocol ((payload4 w).drop 8) ≠ none := by
    unfold quotedProtocol
    have hc1 : ((payload4 w).drop 8).length ≥ 20 := by omega
    simp only [hc1, hv4_q, hihl5_q, and_self, ↓reduceIte]
    intro h; cases h
  obtain ⟨bon, hbon, hbon_spec⟩ := ok_of_spec
    (on_arrival_net_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq gw)
  cases bon with
  | false =>
    refine ⟨s.host, by rw [hpre_eq, hbadq_f]; simp [hbon], Or.inr ?_⟩
    have hnot_arr := hbon_spec rfl
    exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
      ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
        ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inl (by
          dsimp only; rw [UScalar.bv_toNat]; exact hnot_arr), rfl⟩)⟩, rfl, rfl⟩,
      fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
  | true =>
    obtain ⟨qtos, hqtos, hqtosv⟩ := slice_idx_ok qs 1#usize 1 rfl (by omega)
    obtain ⟨s0, hs0, hs0v⟩ := slice_idx_ok qs 12#usize 12 rfl (by omega)
    obtain ⟨s1, hs1, hs1v⟩ := slice_idx_ok qs 13#usize 13 rfl (by omega)
    obtain ⟨s2, hs2, hs2v⟩ := slice_idx_ok qs 14#usize 14 rfl (by omega)
    obtain ⟨s3, hs3, hs3v⟩ := slice_idx_ok qs 15#usize 15 rfl (by omega)
    obtain ⟨d0, hd0, hd0v⟩ := slice_idx_ok qs 16#usize 16 rfl (by omega)
    obtain ⟨d1, hd1, hd1v⟩ := slice_idx_ok qs 17#usize 17 rfl (by omega)
    obtain ⟨d2, hd2, hd2v⟩ := slice_idx_ok qs 18#usize 18 rfl (by omega)
    obtain ⟨d3, hd3, hd3v⟩ := slice_idx_ok qs 19#usize 19 rfl (by omega)
    let qsrc : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [s0, s1, s2, s3])
    let qdst : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [d0, d1, d2, d3])
    have hqtos_w : v4Tos ((payload4 w).drop 8) = qtos.val := by
      unfold v4Tos; rw [hqs_byte 1 (by omega), hqtosv]
    have hqsrc_w : source4 ((payload4 w).drop 8) = natBytes 4 qsrc.val := by
      have hqsv : qsrc.val = be32 ((payload4 w).drop 8) 12 := by
        have h1 := u32_from_be_bytes_val (Array.make 4#usize [s0, s1, s2, s3])
        change qsrc.val = _ at h1; rw [h1, Array.make_val]; unfold be32 beNat
        rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
          hqs_byte 12 (by omega), hqs_byte 13 (by omega), hqs_byte 14 (by omega), hqs_byte 15 (by omega),
          hs0v, hs1v, hs2v, hs3v, byteAt, wire,
          List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          UInt8.toNat_ofBitVec, UScalar.bv_toNat]
      have h4 : (source4 ((payload4 w).drop 8)).length = 4 := by simp [source4, slice]; omega
      rw [← natBytes_addr4 _ h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (source4 ((payload4 w).drop 8)) 0 4 = qsrc.val := by
        rw [hqsv]; unfold source4 be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt qsrc)]
    have hqdst_v : v4Dst ((payload4 w).drop 8) = qdst.val := by
      have hqdv : qdst.val = be32 ((payload4 w).drop 8) 16 := by
        have h1 := u32_from_be_bytes_val (Array.make 4#usize [d0, d1, d2, d3])
        change qdst.val = _ at h1; rw [h1, Array.make_val]; unfold be32 beNat
        rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
          hqs_byte 16 (by omega), hqs_byte 17 (by omega), hqs_byte 18 (by omega), hqs_byte 19 (by omega),
          hd0v, hd1v, hd2v, hd3v, byteAt, wire,
          List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          UInt8.toNat_ofBitVec, UScalar.bv_toNat]
      exact hqdv.symm
    have hqdst_bv : (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat = qdst.val := by
      rw [hqdst_v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt qdst)]
    let kq : PathKey := ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩
    obtain ⟨bdir, hbdir, hbdir_eq⟩ := ok_of_spec
      (is_direct4_spec mem s.host e6 g4 g6 s4 hs4 hs4le qsrc qdst)
    rw [hinv.cfgEq, hs4eq] at hbdir_eq
    have hstep_dir : v4.handle_redirect mem s.host sender msg =
        (if bdir then ok s.host
         else do
           let o ← Host.next_hop4_for_at mem s.host qsrc qdst qtos s.host.now
           match o with
           | none => ok s.host
           | some hop =>
             if hop != sender then ok s.host
             else ok { s.host with
               last4 := (0#u32, none), last4_until := core.num.U64.MAX,
               redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos,
               redirect4_set := true, redirect4_gw := gw }) := by
      rw [hpre_eq, hbadq_f]
      simp only [Bool.false_eq_true, ↓reduceIte, hbon, hqtos, hs0, hs1, hs2, hs3,
        hd0, hd1, hd2, hd3, hbdir, lift, bind_ok, qsrc, qdst]
    cases bdir with
    | true =>
      -- Direct destination: `¬ RedirectAcceptable4`, so `.updateRoute` with `st' = q.paths` satisfies `Answer4`!
      refine ⟨s.host, by rw [hstep_dir]; rfl, Or.inr ?_⟩
      exact hdisc (fun hnoerr => ⟨.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv
          (code.bv.toNat = 1 ∨ code.bv.toNat = 3),
        ⟨fun _ => ⟨d_m, hdm, fun _ =>
          ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
            ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩,
            rfl, ⟨fun hacc => (by
              exfalso
              have hdt := hacc.2.2.1
              dsimp only at hdt
              rw [hqsrc_w, hqdst_bv] at hdt
              change direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false at hdt
              rw [← hbdir_eq] at hdt; cases hdt),
              fun _ => Or.inl rfl⟩⟩,
          fun ⟨e, he⟩ => False.elim (hnoerr e he)⟩,
          fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
            unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩⟩)
    | false =>
      obtain ⟨ohop, hohop, hohop_eq⟩ := ok_of_spec
        (next_hop4_for_at_spec mem s.host s4 hs4 hs4le hinv.defaults.2.1 qsrc qdst qtos s.host.now)
      rw [hinv.cfgEq, hs4eq] at hohop_eq
      cases ohop with
      | none =>
        refine ⟨s.host, by rw [hstep_dir]; simp [hohop], Or.inr ?_⟩
        have hnofh : ¬ FirstHop (hostOf c e4 e6 g4 g6) q.paths kq (natBytes 4 sender.val) := by
          rw [firstHop4_iff_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths]
          rintro ⟨y, hy, _⟩; rw [← hohop_eq] at hy; cases hy
        exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
          ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
            ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inr (by
              dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, hdm_src, hsrc_nb, addr4_natBytes sender, UScalar.bv_toNat]
              exact hnofh), rfl⟩)⟩, rfl, rfl⟩,
          fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
      | some hop =>
        by_cases hne : hop != sender
        · refine ⟨s.host, by rw [hstep_dir]; simp [hohop, hne], Or.inr ?_⟩
          have hhop_ne : hop ≠ sender := bne_iff_ne.mp hne
          have hnofh : ¬ FirstHop (hostOf c e4 e6 g4 g6) q.paths kq (natBytes 4 sender.val) := by
            rw [firstHop4_iff_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths]
            rintro ⟨y, hy, hnb⟩
            rw [← hohop_eq] at hy; injection hy with hy; subst hy
            exact hhop_ne (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hnb.symm))
          exact hdisc (fun _ => ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
              ⟨hown_c, hdst_c, hmean5, Or.inr (Or.inl ⟨Or.inr (by
                dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, hdm_src, hsrc_nb, addr4_natBytes sender, UScalar.bv_toNat]
                exact hnofh), rfl⟩)⟩, rfl, rfl⟩,
            fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩)
        · -- Matching sender AND `icmp.len = 0`: update Redirect cache!
          let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb :=
            { s.host with
              last4 := (0#u32, none), last4_until := core.num.U64.MAX,
              redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos,
              redirect4_set := true, redirect4_gw := gw }
          let st' : HostPaths := { q.paths with routes := [⟨kq, natBytes 4 gw.val⟩] }
          have hp' : PathsInv c (redirOf h') st' := by
            refine ⟨hinv.paths.1, hinv.paths.2.1, ?_, ?_⟩
            · intro e he
              simp only [st', List.mem_singleton] at he; subst he
              exact ⟨fun hc => (by cases hc), fun _ => Or.inl ⟨qsrc, qdst, qtos, gw, by simp [redirOf, h'], rfl, rfl⟩⟩
            · intro rs rd rt rg hro
              simp only [redirOf, h', ↓reduceIte, Option.some.injEq] at hro
              have hrs : qsrc = rs := congrArg Prod.fst hro
              have hrd : qdst = rd := congrArg (fun x => x.2.1) hro
              have hrt : qtos = rt := congrArg (fun x => x.2.2.1) hro
              have hrg : gw = rg := congrArg (fun x => x.2.2.2) hro
              subst hrs; subst hrd; subst hrt; subst hrg
              have hgw4_ne0 : c.gateway4 ≠ 0#u32 := by
                intro hgw0
                have hdir_f : direct4 (hostOf c e4 [] [] []) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false := by
                  rw [← direct4_indep c e4 e6 g4 g6]; exact hbdir_eq.symm
                unfold hop4For at hohop_eq
                rw [hdir_f] at hohop_eq
                cases hro0 : redirOf s.host with
                | none => rw [hro0] at hohop_eq; simp [hgw0] at hohop_eq
                | some q0 => rcases q0 with ⟨a, b, d, g⟩; exact (hinv.paths.2.2.2 a b d g hro0).1 hgw0
              exact ⟨hgw4_ne0, by simp [HostPaths.route, st', kq]⟩
          have hinv' : IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with paths := st' } :=
            { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
              pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
              groups4 := hinv.groups4, groups6 := hinv.groups6,
              last4 := fun _ _ hc => by simp [h'] at hc,
              last4Redir := fun _ => rfl,
              last6 := hinv.last6, reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
              owed := hinv.owed, icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize,
              owedOk := fun f hf => (by rw [howed_nil] at hf; cases hf),
              limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow, paths := hp',
              sent4Atomic := hinv.sent4Atomic, noIpsec := hinv.noIpsec, defaults := hinv.defaults }
          have hred_ok : Redirected q.paths (source4 w) kq (natBytes 4 gw.val) st' :=
            ⟨by simp [HostPaths.route, st'], fun e he => Or.inr (by simpa [st'] using he), rfl, rfl, Or.inl rfl⟩
          refine ⟨h', by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, hohop, hne, bind_ok, h'], Or.inr ?_⟩
          have hno_err : ∀ e, ¬ Icmp4HasError d_m.payload e := by
            intro e he
            rw [hdm_pay] at he
            have hhl_le_q : v4HeaderLen ((payload4 w).drop 8) ≤ ((payload4 w).drop 8).length := by
              have : ¬ qs.length < qhl.val := fun h => hbadq.2 (by scalar_tac)
              omega
            cases e with
            | truncated =>
              unfold Icmp4HasError icmpType at he; rw [ht5, hmlen] at he
              rw [show icmp4MinLength 5 = 8 by decide] at he
              omega
            | badChecksum => exact he.2 hcv
            | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [ht5] at he; simp at he
            | undefinedCode => unfold Icmp4HasError icmp4CodeZeroTypes icmpType at he; rw [ht5] at he; simp at he
            | shortQuote =>
              unfold Icmp4HasError icmpType at he
              simp only [ht5, show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega, ↓reduceIte] at he
              omega
          refine ⟨.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv
              (code.bv.toNat = 1 ∨ code.bv.toNat = 3), st',
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨_, spec_c, hmean5, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, hmean5, Or.inl ⟨by simpa using hcode_le3, hqp_some, rfl⟩⟩,
                rfl, ⟨fun _ => by dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat]; exact hred_ok,
                  fun _ => Or.inr (by dsimp only; rw [hqsrc_w, hqdst_bv, hqtos_w, UScalar.bv_toNat]; exact hred_ok)⟩⟩,
              fun ⟨e, he⟩ => False.elim (hno_err e he)⟩,
             fun hnia => False.elim (hnia ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => by
               unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩)⟩,
            hinv', rfl, rfl⟩

/-! ## `v4.reverse_source_route`, `v4.send_echo_with_route`, and `v4.echo` -/

private theorem reverse_source_route_loop0_spec (opts : Slice U8) (hopts_len : opts.length ≤ 40) :
    ∀ (n : Nat) (pos : Usize), opts.length - pos.val ≤ n →
      ∀ (fp : Usize) (fk : U8) (fl : Usize) (dn : Bool),
        (dn = true → v4.reverse_source_route_loop0 opts pos fp fk fl true = ok (fp, fk, fl)) ∧
        (dn = false →
          (frameIpv4Options (20 + pos.val) ((wire opts.val).drop pos.val)).error = none →
          v4.reverse_source_route_loop0 opts pos fp fk fl false ⦃ res =>
            let items := (frameIpv4Options (20 + pos.val) ((wire opts.val).drop pos.val)).items
            match items.find? (fun x => match x.2 with | .tlv t _ _ => t = 131 ∨ t = 137 | _ => false) with
            | none => res = (fp, fk, fl)
            | some (p, .tlv t len d) =>
                res.1.val = p - 20 ∧ 20 ≤ p ∧ res.1.val < opts.length ∧
                res.2.1.val = t ∧ res.2.2.val = len ∧ 2 ≤ len ∧ res.1.val + len ≤ opts.length ∧
                d = ((wire opts.val).drop (res.1.val + 2)).take (len - 2)
            | some (_, .single _) => False ⦄) := by
  intro n
  induction n with
  | zero =>
    intro pos hle fp fk fl dn
    refine ⟨fun _ => by rw [v4.reverse_source_route_loop0]; simp, fun _ _ => ?_⟩
    rw [v4.reverse_source_route_loop0]
    have hge : ¬ (pos < Slice.len opts) := by scalar_tac
    simp only [hge, Bool.false_and, ↓reduceIte, WP.spec_ok]
    have hdrop : (wire opts.val).drop pos.val = [] := by
      rw [List.drop_eq_nil_iff, wire_length]; simpa [Slice.length] using (by omega : opts.length ≤ pos.val)
    rw [hdrop]; simp [frameIpv4Options]
  | succ n ih =>
    intro pos hle fp fk fl dn
    refine ⟨fun _ => by rw [v4.reverse_source_route_loop0]; simp, fun _ herr => ?_⟩
    rw [v4.reverse_source_route_loop0]
    by_cases hlt : pos < Slice.len opts
    · simp only [hlt, Bool.not_false, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
      have hpos_lt : pos.val < opts.length := by scalar_tac
      have hpos_vl : pos.val < opts.val.length := by simpa [Slice.length] using hpos_lt
      have hdrop_cons : (wire opts.val).drop pos.val =
          UInt8.ofBitVec (opts.val[pos.val]'hpos_vl).bv :: (wire opts.val).drop (pos.val + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [wire_length]; exact hpos_vl)]; simp [wire]
      step with Slice.index_usize_spec opts pos hpos_lt as ⟨kind, hkind⟩
      have hk_b : (UInt8.ofBitVec (opts.val[pos.val]'hpos_vl).bv).toNat = kind.val := by
        rw [← hkind]; rfl
      by_cases hk0 : kind = 0#u8
      · simp only [hk0, ↓reduceIte]
        rw [v4.reverse_source_route_loop0]; simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have h0 : (UInt8.ofBitVec (opts.val[pos.val]'hpos_vl).bv).toNat = 0 := by rw [hk_b, hk0]; rfl
        rw [hdrop_cons, Ipv4Options.frame0 _ _ _ h0]; simp [List.find?]
      · simp only [hk0, ↓reduceIte]
        have hk0v : (UInt8.ofBitVec (opts.val[pos.val]'hpos_vl).bv).toNat ≠ 0 := by
          rw [hk_b]; intro h; exact hk0 (UScalar.eq_of_val_eq h)
        by_cases hk1 : kind = 1#u8
        · simp only [hk1, ↓reduceIte]
          have h1 : (UInt8.ofBitVec (opts.val[pos.val]'hpos_vl).bv).toNat = 1 := by rw [hk_b, hk1]; rfl
          step as ⟨pos1, hpos1⟩
          rw [hdrop_cons, Ipv4Options.frame1 _ _ _ h1] at herr ⊢
          have hpos1_eq : 20 + pos.val + 1 = 20 + pos1.val := by omega
          rw [hpos1_eq, ← hpos1] at herr ⊢
          simpa [List.find?_cons] using (ih pos1 (by omega) fp fk fl false).2 rfl herr
        · simp only [hk1, ↓reduceIte]
          have hk1v : (UInt8.ofBitVec (opts.val[pos.val]'hpos_vl).bv).toNat ≠ 1 := by
            rw [hk_b]; intro h; exact hk1 (UScalar.eq_of_val_eq h)
          step as ⟨p1, hp1⟩
          by_cases hge1 : p1 >= Slice.len opts
          · exfalso
            have hnil : (wire opts.val).drop (pos.val + 1) = [] := by
              rw [List.drop_eq_nil_iff, wire_length]; scalar_tac
            rw [hdrop_cons, hnil] at herr
            exact Ipv4Options.frame_short _ _ hk0v hk1v herr
          · simp only [hge1, ↓reduceIte]
            have hp1_lt : p1.val < opts.length := by scalar_tac
            have hp1_vl : p1.val < opts.val.length := by simpa [Slice.length] using hp1_lt
            have hdrop1 : (wire opts.val).drop (pos.val + 1) =
                UInt8.ofBitVec (opts.val[p1.val]'hp1_vl).bv :: (wire opts.val).drop (pos.val + 2) := by
              rw [show pos.val + 1 = p1.val by omega, List.drop_eq_getElem_cons (by rw [wire_length]; exact hp1_vl)]
              simp [wire, show p1.val + 1 = pos.val + 2 by omega]
            obtain ⟨lb, hlb_op, hlb⟩ := slice_idx_ok opts p1 p1.val rfl hp1_lt
            rw [hlb_op, bind_ok]
            simp only [lift, bind_ok]
            let lenU : Usize := UScalar.cast .Usize lb
            have hlen_val : lenU.val = lb.val := U8.cast_Usize_val_eq lb
            have hlb_b : (UInt8.ofBitVec (opts.val[p1.val]'hp1_vl).bv).toNat = lenU.val := by
              rw [hlen_val, ← hlb]; rfl
            have hlen_lt256 : lenU.val < 256 := by rw [hlen_val]; exact u8_lt lb
            have hsum_le : pos.val + lenU.val ≤ Usize.max := by
              have : pos.val + lenU.val < 40 + 256 := by omega
              scalar_tac
            obtain ⟨p_end, hp_end_op, hp_end⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := lenU) hsum_le)
            rw [hp_end_op, bind_ok]
            by_cases hbad : ((lenU < 2#usize) || (p_end > Slice.len opts)) = true
            · exfalso
              have hbad' : lenU.val < 2 ∨ opts.length < pos.val + lenU.val := by
                rw [Bool.or_eq_true] at hbad; rcases hbad with h1 | h2 <;> [left; right] <;> scalar_tac
              have hbad_f : (UInt8.ofBitVec (opts.val[p1.val]'hp1_vl).bv).toNat < 2 ∨
                  ((wire opts.val).drop (pos.val + 2)).length < (UInt8.ofBitVec (opts.val[p1.val]'hp1_vl).bv).toNat - 2 := by
                rw [hlb_b, List.length_drop, wire_length]; simp only [Slice.length] at hbad'; omega
              rw [hdrop_cons, hdrop1] at herr
              exact Ipv4Options.frame_bad _ _ _ _ hk0v hk1v hbad_f herr
            · have hbad_f : ((lenU < 2#usize) || (p_end > Slice.len opts)) = false := Bool.eq_false_iff.mpr hbad
              rw [hbad_f]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Bool.or_eq_true, not_or] at hbad
              have hlen2 : 2 ≤ lenU.val := by
                by_contra h; exact hbad.1 (by scalar_tac)
              have hend_le : pos.val + lenU.val ≤ opts.length := by
                by_contra h; exact hbad.2 (by scalar_tac)
              have hfit : ¬ ((UInt8.ofBitVec (opts.val[p1.val]'hp1_vl).bv).toNat < 2 ∨
                  (UInt8.ofBitVec (opts.val[p1.val]'hp1_vl).bv).toNat - 2 > ((wire opts.val).drop (pos.val + 2)).length) := by
                rw [hlb_b, List.length_drop, wire_length]; simp only [Slice.length] at hend_le; omega
              rw [hdrop_cons, hdrop1, Ipv4Options.frame_tlv _ _ _ _ hk0v hk1v hfit] at herr ⊢
              by_cases hsr : ((kind = 131#u8) || (kind = 137#u8)) = true
              · simp only [hsr, ↓reduceIte]
                rw [v4.reverse_source_route_loop0]; simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                have hsr_v : kind.val = 131 ∨ kind.val = 137 := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hsr
                  rcases hsr with h | h <;> [left; right] <;> (rw [h]; rfl)
                have hpred : (decide (kind.val = 131 ∨ kind.val = 137)) = true := decide_eq_true hsr_v
                simp only [List.find?_cons, hk_b, hpred, ↓reduceIte]
                refine ⟨by omega, by omega, hpos_lt, trivial, hlb_b.symm, hlen2, hend_le, ?_⟩
                rw [hlb_b]
              · simp only [hsr, Bool.false_eq_true, ↓reduceIte]
                have hnsr : ¬ (kind.val = 131 ∨ kind.val = 137) := by
                  rintro (h | h)
                  · exact hsr (by simp [UScalar.eq_of_val_eq (by rw [h]; rfl : kind.val = (131#u8 : U8).val)])
                  · exact hsr (by simp [UScalar.eq_of_val_eq (by rw [h]; rfl : kind.val = (137#u8 : U8).val)])
                have hdrop_next : ((wire opts.val).drop (pos.val + 2)).drop (lenU.val - 2) =
                    (wire opts.val).drop p_end.val := by
                  rw [List.drop_drop]; congr 1; omega
                have hpos_next : 20 + pos.val + lenU.val = 20 + p_end.val := by omega
                rw [hlb_b, hdrop_next, hpos_next] at herr ⊢
                simp only [List.find?_cons, hk_b, decide_eq_false hnsr]
                exact (ih p_end (by omega) fp fk fl false).2 rfl herr
    · simp only [hlt, Bool.not_false, Bool.false_and, ↓reduceIte, WP.spec_ok]
      have hdrop : (wire opts.val).drop pos.val = [] := by
        rw [List.drop_eq_nil_iff, wire_length]; scalar_tac
      rw [hdrop]; simp [frameIpv4Options]

private theorem reverse_source_route_loop1_spec (opts : Slice U8) (fp count_all : Usize)
    (hcnt : count_all.val ≤ 9) (hbound : fp.val + 3 + count_all.val * 4 ≤ opts.length) :
    ∀ (n : Nat) (k : Usize) (hops : Std.Array U32 9#usize), count_all.val - k.val ≤ n →
      ∀ (hkle : k.val ≤ count_all.val),
      (∀ j (hj : j < k.val), (hops.val[j]'(by have h9 : hops.val.length = 9 := hops.property.trans (by rfl); omega)).val = be32 (wire opts.val) (fp.val + 3 + j * 4)) →
      v4.reverse_source_route_loop1 opts fp hops count_all k ⦃ res =>
        ∀ j (hj : j < count_all.val), (res.val[j]'(by have h9 : res.val.length = 9 := res.property.trans (by rfl); omega)).val = be32 (wire opts.val) (fp.val + 3 + j * 4) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hops hk hkle hprev
    rw [v4.reverse_source_route_loop1]
    have hge : ¬ (k < count_all) := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok]
    intro j hj; exact hprev j (by omega)
  | succ n ih =>
    intro k hops hk hkle hprev
    rw [v4.reverse_source_route_loop1]
    by_cases hlt : k < count_all
    · simp only [hlt, ↓reduceIte]
      have hkv : k.val < count_all.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨off, hoff⟩
      have hoff_eq : off.val = fp.val + 3 + k.val * 4 := by omega
      obtain ⟨b0, hb0_op, hb0⟩ := slice_idx_ok opts off off.val rfl (by omega)
      rw [hb0_op, bind_ok]
      step as ⟨o1, ho1⟩
      obtain ⟨b1, hb1_op, hb1⟩ := slice_idx_ok opts o1 o1.val rfl (by omega)
      rw [hb1_op, bind_ok]
      step as ⟨o2, ho2⟩
      obtain ⟨b2, hb2_op, hb2⟩ := slice_idx_ok opts o2 o2.val rfl (by omega)
      rw [hb2_op, bind_ok]
      step as ⟨o3, ho3⟩
      obtain ⟨b3, hb3_op, hb3⟩ := slice_idx_ok opts o3 o3.val rfl (by omega)
      rw [hb3_op, bind_ok]
      simp only [lift, bind_ok]
      let v : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3])
      have hv_eq : v.val = be32 (wire opts.val) (fp.val + 3 + k.val * 4) := by
        have h1 := u32_from_be_bytes_val (Array.make 4#usize [b0, b1, b2, b3])
        change v.val = _ at h1; rw [h1, Array.make_val]; unfold be32 beNat
        rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        have hbw : ∀ t (ht : t < opts.length), byteAt (wire opts.val) t = (opts.val[t]'(by simpa [Slice.length] using ht)).val := by
          intro t ht; rw [byteAt_wire opts.val t (by simpa [Slice.length] using ht)]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        rw [hbw (fp.val + 3 + k.val * 4) (by omega),
            hbw (fp.val + 3 + k.val * 4 + 1) (by omega),
            hbw (fp.val + 3 + k.val * 4 + 2) (by omega),
            hbw (fp.val + 3 + k.val * 4 + 3) (by omega)]
        have hidx : ∀ (i j : Nat) (hi : i < opts.val.length) (hj : j < opts.val.length), i = j → opts.val[i]'hi = opts.val[j]'hj :=
          fun _ _ _ _ h => by subst h; rfl
        have hg0 : opts.val[fp.val + 3 + k.val * 4]'(by simp only [Slice.length] at hbound; omega) = b0 := by
          rw [hb0]; exact hidx _ _ _ _ hoff_eq.symm
        have hg1 : opts.val[fp.val + 3 + k.val * 4 + 1]'(by simp only [Slice.length] at hbound; omega) = b1 := by
          rw [hb1]; exact hidx _ _ _ _ (by omega)
        have hg2 : opts.val[fp.val + 3 + k.val * 4 + 2]'(by simp only [Slice.length] at hbound; omega) = b2 := by
          rw [hb2]; exact hidx _ _ _ _ (by omega)
        have hg3 : opts.val[fp.val + 3 + k.val * 4 + 3]'(by simp only [Slice.length] at hbound; omega) = b3 := by
          rw [hb3]; exact hidx _ _ _ _ (by omega)
        rw [hg0, hg1, hg2, hg3]
        simp only [byteAt, wire, List.map_cons, List.map_nil,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some,
          UInt8.toNat_ofBitVec, UScalar.bv_toNat]
      step with Array.update_spec hops k v (by scalar_tac) as ⟨a, ha⟩
      step as ⟨k1, hk1⟩
      apply ih k1 a (by omega) (by omega)
      intro j hj
      rw [ha]; simp only [Array.set]
      by_cases hjk : j = k.val
      · subst hjk; rw [List.getElem_set_self]; exact hv_eq
      · rw [List.getElem_set_ne (Ne.symm hjk)]; exact hprev j (by omega)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hge : count_all.val ≤ k.val := by scalar_tac
      intro j hj; exact hprev j (by omega)

private theorem reverse_source_route_loop2_spec (hops : Std.Array U32 9#usize) (start n_gw : Usize)
    (hsum : start.val + n_gw.val ≤ 9) (hpos : 1 ≤ n_gw.val) :
    ∀ (n : Nat) (r : Usize) (rev : Std.Array U32 9#usize), (n_gw.val - 1) - r.val ≤ n →
      ∀ (hle : r.val ≤ n_gw.val - 1),
      (∀ j (hj : j < r.val), (rev.val[j]'(by have h9 : rev.val.length = 9 := rev.property.trans (by rfl); omega)) = (hops.val[start.val + n_gw.val - 2 - j]'(by have h9 : hops.val.length = 9 := hops.property.trans (by rfl); omega))) →
      v4.reverse_source_route_loop2 hops start n_gw rev r ⦃ res =>
        ∀ j (hj : j < n_gw.val - 1), (res.val[j]'(by have h9 : res.val.length = 9 := res.property.trans (by rfl); omega)) = (hops.val[start.val + n_gw.val - 2 - j]'(by have h9 : hops.val.length = 9 := hops.property.trans (by rfl); omega)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro r rev hr hle hprev
    rw [v4.reverse_source_route_loop2]
    step as ⟨i, hi⟩
    have hge : ¬ (i < n_gw) := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok]
    intro j hj; exact hprev j (by omega)
  | succ n ih =>
    intro r rev hr hle hprev
    rw [v4.reverse_source_route_loop2]
    step as ⟨i, hi⟩
    by_cases hlt : i < n_gw
    · simp only [hlt, ↓reduceIte]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step with Array.index_usize_spec hops i3 (by scalar_tac) as ⟨hv, hhv⟩
      step with Array.update_spec rev r hv (by scalar_tac) as ⟨a, ha⟩
      apply ih i a (by scalar_tac) (by scalar_tac)
      intro j hj
      rw [ha]; simp only [Array.set]
      by_cases hjr : j = r.val
      · subst hjr; rw [List.getElem_set_self, hhv]; congr 1; omega
      · rw [List.getElem_set_ne (Ne.symm hjr)]; exact hprev j (by scalar_tac)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      intro j hj; exact hprev j (by scalar_tac)

private theorem find_source_route_interpret (items : List (Nat × RawOption))
    (os : List (Nat × Ipv4Option)) (hi : interpretAll items = .ok os) :
    (match items.find? (fun x => match x.2 with | .tlv t _ _ => t = 131 ∨ t = 137 | _ => false) with
     | none => (os.map Prod.snd).find? Ipv4Option.isSourceRoute = none
     | some (p, .tlv t len d) =>
         (t = 131 ∨ t = 137) ∧ ipv4OptionErrors p (.tlv t len d) = [] ∧
         (os.map Prod.snd).find? Ipv4Option.isSourceRoute =
           some (if t = 131 then .looseSourceRoute (byteAt d 0) (addrList (d.drop 1))
                 else .strictSourceRoute (byteAt d 0) (addrList (d.drop 1)))
     | some (_, .single _) => False) := by
  induction items generalizing os with
  | nil => simp [interpretAll] at hi; subst hi; rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, r⟩
    unfold interpretAll at hi; simp only [Bind.bind, Except.bind] at hi
    cases h1 : interpretIpv4Option p r with
    | error _ => rw [h1] at hi; cases hi
    | ok o =>
      rw [h1] at hi
      cases h2 : interpretAll tl with
      | error _ => rw [h2] at hi; cases hi
      | ok rest =>
        rw [h2] at hi; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hi; subst os
        have hok : ipv4OptionErrors p r = [] ∧ o = decodeIpv4Option r := by
          unfold interpretIpv4Option at h1
          cases he : ipv4OptionErrors p r with
          | nil => rw [he] at h1; injection h1 with ho; exact ⟨rfl, ho.symm⟩
          | cons _ _ => rw [he] at h1; cases h1
        cases r with
        | single k =>
          have hns : o.isSourceRoute = false := by
            rw [hok.2]; cases k <;> rfl
          simpa [List.find?_cons, hns] using ih rest h2
        | tlv t len d =>
          by_cases hsr : t = 131 ∨ t = 137
          · have ho_eq : o = if t = 131 then .looseSourceRoute (byteAt d 0) (addrList (d.drop 1))
                else .strictSourceRoute (byteAt d 0) (addrList (d.drop 1)) := by
              rw [hok.2]; unfold decodeIpv4Option
              rcases hsr with rfl | rfl <;> simp
            have hiss : o.isSourceRoute = true := by
              rw [ho_eq]; rcases hsr with rfl | rfl <;> rfl
            simp only [List.find?_cons, List.map_cons, decide_eq_true hsr, hiss]
            exact ⟨hsr, hok.1, by rw [ho_eq]⟩
          · have hns : o.isSourceRoute = false := by
              rw [hok.2]; unfold decodeIpv4Option
              by_cases h130 : t = 130 ∧ len = 11; · simp [h130, Ipv4Option.isSourceRoute]
              by_cases h136 : t = 136 ∧ len = 4; · simp [h130, h136, Ipv4Option.isSourceRoute]
              by_cases h148 : t = 148; · simp [h130, h136, h148, Ipv4Option.isSourceRoute]
              by_cases h68 : t = 68; · simp [h130, h136, h148, h68, Ipv4Option.isSourceRoute]
              by_cases h7 : t = 7
              · simp [h130, h136, h148, h68, h7, show t ≠ 131 by omega, show t ≠ 137 by omega, Ipv4Option.isSourceRoute]
              · simp [h130, h136, h148, h68, h7, show t ≠ 131 by omega, show t ≠ 137 by omega, Ipv4Option.isSourceRoute]
            simp only [List.find?_cons, List.map_cons, decide_eq_false hsr, hns]
            exact ih rest h2

private theorem reverse_source_route_spec (w : List UInt8) (hw : WellFormed4 w) (hclean : Clean4 w)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m)
    (src : U32) (hsrc : src.val = v4Src w)
    (opts : Slice U8) (hopts : wire opts.val = slice w 20 (v4HeaderLen w - 20)) :
    v4.reverse_source_route src opts ⦃ res =>
      match res with
      | none =>
          v4ReplyTarget d_m = src.bv ∧
          (∀ out : Ipv4Datagram, out.header.dst = src.bv → ReturnRouteRule d_m out)
      | some (opt_kind, dst, hops, count) =>
          (opt_kind = 131#u8 ∨ opt_kind = 137#u8) ∧
          1 ≤ count.val ∧ count.val ≤ 9 ∧
          v4ReplyTarget d_m = dst.bv ∧
          (let route' := (hops.val.take count.val).map UScalar.bv
           ∀ out : Ipv4Datagram, out.header.dst = dst.bv →
             (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 route'
              else Ipv4Option.strictSourceRoute 4 route') ∈ out.header.options →
             ReturnRouteRule d_m out) ⦄ := by
  have hopts_len : opts.length ≤ 40 := by
    have : opts.length = (wire opts.val).length := by rw [wire_length]
    rw [this, hopts]; unfold slice; simp only [List.length_take, List.length_drop]
    unfold v4HeaderLen; have : v4Ihl w < 16 := by unfold v4Ihl; omega
    omega
  have hsrc_dm : d_m.header.src = src.bv := by
    unfold ipv4Meaning at hdm; dsimp only at hdm
    split at hdm
    · split at hdm
      · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hsrc, Nat.mod_eq_of_lt (u32_lt src)])
      · cases hdm
    · cases hdm
  obtain ⟨herr_opt, hall_opt⟩ := (options_fault_none_iff w hw).mp hclean
  rw [← hopts] at herr_opt hall_opt
  have hos_ex : ∃ os, interpretAll (frameIpv4Options 20 (wire opts.val)).items = .ok os ∧
      d_m.header.options = os.map Prod.snd := by
    unfold ipv4Meaning at hdm; dsimp only at hdm
    rw [← hopts] at hdm
    split at hdm
    · cases hi : interpretAll (frameIpv4Options 20 (wire opts.val)).items with
      | error _ => rw [hi] at hdm; cases hdm
      | ok os => rw [hi] at hdm; injection hdm with hd; subst hd; exact ⟨os, rfl, rfl⟩
    · cases hdm
  obtain ⟨os, hos, hd_opts⟩ := hos_ex
  have hfind_int := find_source_route_interpret _ os hos
  unfold v4.reverse_source_route
  dsimp only
  have hloop0 := (reverse_source_route_loop0_spec opts hopts_len opts.length 0#usize (by simp)
    (Slice.len opts) 0#u8 0#usize false).2 rfl (by simpa using herr_opt)
  obtain ⟨⟨fp1, fk, fl⟩, hloop0_op, h0⟩ := ok_of_spec hloop0
  rw [hloop0_op, bind_ok]
  change (if ((fp1 >= Slice.len opts) || (fl < 3#usize)) = true then ok none else _) ⦃ _ ⦄
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero, List.drop_zero] at h0
  cases hfi : (frameIpv4Options 20 (wire opts.val)).items.find?
      (fun x => match x.2 with | .tlv t _ _ => t = 131 ∨ t = 137 | _ => false) with
  | none =>
    rw [hfi] at h0 hfind_int
    injection h0 with hfp1 hrest; injection hrest with hfk hfl
    subst hfp1; subst hfk; subst hfl
    have hcond : ((Slice.len opts >= Slice.len opts) || (0#usize < 3#usize)) = true := by
      simp [show Slice.len opts >= Slice.len opts by scalar_tac]
    rw [hcond]; simp only [↓reduceIte, WP.spec_ok]
    refine ⟨by unfold v4ReplyTarget; rw [hd_opts, hfind_int, hsrc_dm],
      fun out hout => by unfold ReturnRouteRule; rw [hd_opts, hfind_int, hsrc_dm]; exact hout⟩
  | some pair =>
    rcases pair with ⟨p, r⟩
    cases r with
    | single _ => rw [hfi] at h0; exact False.elim h0
    | tlv t len d =>
      rw [hfi] at h0 hfind_int
      obtain ⟨hfp1_eq, hp20, hfp1_lt, hfk_eq, hfl_eq, hlen2, hfp1_len, hd_eq⟩ := h0
      obtain ⟨ht_sr, hopterr, hos_find⟩ := hfind_int
      have hmem_raw : (p, RawOption.tlv t len d) ∈ (frameIpv4Options 20 (wire opts.val)).items :=
        List.mem_of_find?_eq_some hfi
      have hopen_f := (hall_opt p (.tlv t len d) hmem_raw).2
      have hlen_ge3_mod : len ≥ 3 ∧ (len - 3) % 4 = 0 := by
        unfold ipv4OptionErrors at hopterr; dsimp only at hopterr
        rcases ht_sr with rfl | rfl <;>
          (simp only [show (131 : Nat) ≠ 68 by decide, show (137 : Nat) ≠ 68 by decide,
             show (131 : Nat) = 131 ∨ (131 : Nat) = 137 ∨ (131 : Nat) = 7 by decide,
             show (137 : Nat) = 131 ∨ (137 : Nat) = 137 ∨ (137 : Nat) = 7 by decide,
             ↓reduceIte] at hopterr;
           by_cases hlt3 : len < 3
           · simp [hlt3] at hopterr
           · simp only [hlt3, ↓reduceIte, List.append_eq_nil_iff] at hopterr
             exact ⟨by omega, by by_contra hne; simp [hne] at hopterr⟩)
      have hd_len : d.length = len - 2 := by
        rw [hd_eq, List.length_take, List.length_drop, wire_length]; simp only [Slice.length] at hfp1_len; omega
      have hroute_len : routeLen (addrList (d.drop 1)) = len := by
        unfold routeLen addrList; simp only [List.length_map, List.length_range, List.length_drop, hd_len]; omega
      have hptr_gt : byteAt d 0 > routeLen (addrList (d.drop 1)) := by
        unfold Ipv4Options.openRoute at hopen_f
        rcases ht_sr with rfl | rfl <;> (simp only [true_or, or_true, true_and, decide_eq_false_iff_not, not_le] at hopen_f; omega)
      have hnot_bad : ((fp1 >= Slice.len opts) || (fl < 3#usize)) = false :=
        Bool.eq_false_iff.mpr (by rw [Bool.or_eq_true, not_or]; constructor <;> scalar_tac)
      rw [hnot_bad]; simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨i1, hi1⟩
      step as ⟨n_all, hn_all⟩
      have hn_all_eq : n_all.val = (len - 3) / 4 := by omega
      have hn_all_le9 : n_all.val ≤ 9 := by omega
      have hal_len : (addrList (d.drop 1)).length = n_all.val := by
        unfold addrList; simp only [List.length_map, List.length_range, List.length_drop, hd_len]; omega
      by_cases hn0 : n_all = 0#usize
      · simp only [hn0, ↓reduceIte]
        rw [WP.spec_ok]
        have hal_nil : addrList (d.drop 1) = [] := List.eq_nil_of_length_eq_zero (by rw [hal_len, hn0]; rfl)
        constructor
        · unfold v4ReplyTarget; rw [hd_opts, hos_find, hsrc_dm]
          rcases ht_sr with rfl | rfl <;> simp [hal_nil]
        · intro out hout
          unfold ReturnRouteRule; rw [hd_opts, hos_find, hsrc_dm]
          rcases ht_sr with rfl | rfl <;>
            exact ⟨by simpa [hal_nil] using hptr_gt, src.bv, [],
              by unfold ReturnSourceRoute; simp [hal_nil], hout, Or.inl rfl⟩
      · simp only [hn0, ↓reduceIte]
        have hn_pos : 1 ≤ n_all.val := by
          have : n_all.val ≠ 0 := fun h => hn0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
          omega
        have hnot_gt9 : ¬ (n_all > 9#usize) := by scalar_tac
        simp only [hnot_gt9, ↓reduceIte, bind_ok]
        have hbound1 : fp1.val + 3 + n_all.val * 4 ≤ opts.length := by omega
        have hloop1 := reverse_source_route_loop1_spec opts fp1 n_all hn_all_le9 hbound1
          n_all.val 0#usize (Array.repeat 9#usize 0#u32) (by simp) (by simp) (fun _ h => by omega)
        apply WP.spec_bind hloop1
        intro hops1 hhops1
        have hhops_al : (hops1.val.take n_all.val).map UScalar.bv = addrList (d.drop 1) := by
          apply List.ext_getElem
          · simp [hal_len, hn_all_le9]
          · intro j hj1 hj2
            simp only [List.getElem_map, List.getElem_take]
            unfold addrList; simp only [List.getElem_map, List.getElem_range]
            apply BitVec.eq_of_toNat_eq
            rw [UScalar.bv_toNat, hhops1 j (by simp at hj1; omega), BitVec.toNat_ofNat]
            have hlt : be32 (d.drop 1) (j * 4) < 2 ^ 32 := IpLayerWire.beNat_lt _ _ 4
            rw [Nat.mod_eq_of_lt hlt]
            have hbe_eq : be32 (wire opts.val) (fp1.val + 3 + j * 4) = be32 (d.drop 1) (j * 4) := by
              unfold be32 beNat; congr 1
              -- Both read bytes `fp1 + 3 + j*4 + k` for `k < 4`:
              have hba_eq : ∀ k < 4, byteAt (wire opts.val) (fp1.val + 3 + j * 4 + k) =
                  byteAt (d.drop 1) (j * 4 + k) := by
                intro k hk
                rw [hd_eq]; unfold byteAt
                rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
                congr 1; omega
              rw [show List.range 4 = [0, 1, 2, 3] from rfl]
              simp only [List.foldl_cons, List.foldl_nil, hba_eq 0 (by omega), hba_eq 1 (by omega),
                hba_eq 2 (by omega), hba_eq 3 (by omega)]
            exact hbe_eq
        step with Array.index_usize_spec hops1 0#usize (by simp) as ⟨h0v, hh0v⟩
        simp only [lift, bind_ok]
        let stU : Usize := core.convert.num.FromUsizeBool.from (h0v = src)
        have hstU_val : stU.val = if h0v = src then 1 else 0 := by
          dsimp only [stU]; cases h : (decide (h0v = src)) <;> simp [core.convert.num.FromUsizeBool.from, h]
        step as ⟨n_gw, hn_gw⟩
        have hngw_val : n_gw.val = n_all.val - stU.val := by omega
        by_cases hngw0 : n_gw = 0#usize
        · simp only [hngw0, ↓reduceIte, WP.spec_ok]
          -- `n_all = 1` and `h0v = src`, so `addrList (d.drop 1) = [src.bv]`!
          have hn1 : n_all.val = 1 ∧ h0v = src := by
            have : n_gw.val = 0 := by rw [hngw0]; rfl
            by_cases he : h0v = src
            · rw [hstU_val, if_pos he] at hngw_val; exact ⟨by omega, he⟩
            · rw [hstU_val, if_neg he] at hngw_val; omega
          have hal_sing : addrList (d.drop 1) = [src.bv] := by
            rw [← hhops_al, hn1.1]
            have : hops1.val.take 1 = [hops1.val[0]'(by simp)] := by
              cases hv : hops1.val with
              | nil => have := hops1.property; rw [hv] at this; simp at this
              | cons a _ => simp
            rw [this, List.map_singleton, ← hh0v, hn1.2]
          constructor
          · unfold v4ReplyTarget; rw [hd_opts, hos_find, hsrc_dm]
            rcases ht_sr with rfl | rfl <;> simp [hal_sing]
          · intro out hout
            unfold ReturnRouteRule; rw [hd_opts, hos_find, hsrc_dm]
            rcases ht_sr with rfl | rfl <;>
              exact ⟨by simpa [hal_sing] using hptr_gt, src.bv, [],
                by unfold ReturnSourceRoute; simp [hal_sing], hout, Or.inl rfl⟩
        · simp only [hngw0, ↓reduceIte]
          have hngw_pos : 1 ≤ n_gw.val := by
            have : n_gw.val ≠ 0 := fun h => hngw0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
            omega
          step as ⟨i3, hi3⟩
          step as ⟨i4, hi4⟩
          step with Array.index_usize_spec hops1 i4 (by scalar_tac) as ⟨dst, hdst⟩
          have hloop2 := reverse_source_route_loop2_spec hops1 stU n_gw (by omega) hngw_pos
            (n_gw.val - 1) 0#usize (Array.repeat 9#usize 0#u32) (by simp) (by omega) (fun _ h => by omega)
          apply WP.spec_bind hloop2
          intro rev1 hrev1
          step as ⟨i5, hi5⟩
          step with Array.update_spec rev1 i5 src (by scalar_tac) as ⟨rev2, hrev2⟩
          rw [WP.spec_ok]
          have hfk_or : fk = 131#u8 ∨ fk = 137#u8 := by
            rcases ht_sr with rfl | rfl
            · left; exact UScalar.eq_of_val_eq hfk_eq
            · right; exact UScalar.eq_of_val_eq hfk_eq
          -- Relate `gateways` to `hops1[stU .. n_all]`!
          have hlast_eq : (addrList (d.drop 1)).reverse.head? = some dst.bv := by
            rw [← hhops_al, ← List.getLast?_eq_head?_reverse]
            have hne : (hops1.val.take n_all.val).map UScalar.bv ≠ [] := by simp; omega
            rw [List.getLast?_eq_some_getLast hne]
            congr 1
            rw [List.getLast_eq_getElem]
            simp only [List.length_map, List.length_take, List.getElem_map, List.getElem_take]
            rw [hdst]; congr 1; congr 1
            have : min n_all.val hops1.val.length = n_all.val := Nat.min_eq_left (by simp; omega)
            omega
          have hv4rt : v4ReplyTarget d_m = dst.bv := by
            unfold v4ReplyTarget; rw [hd_opts, hos_find]
            cases hrev_l : (addrList (d.drop 1)).reverse with
            | nil => rw [hrev_l] at hlast_eq; cases hlast_eq
            | cons hp tl =>
              rw [hrev_l] at hlast_eq; injection hlast_eq with hhp
              rcases ht_sr with rfl | rfl <;> exact hhp
          have hret_sr : ReturnSourceRoute src.bv (addrList (d.drop 1)) dst.bv
              ((rev2.val.take n_gw.val).map UScalar.bv) := by
            unfold ReturnSourceRoute
            have hgw_eq : (match addrList (d.drop 1) with
                | s :: rest => if s = src.bv then rest else addrList (d.drop 1)
                | [] => []) = ((hops1.val.take n_all.val).drop stU.val).map UScalar.bv := by
              rw [← hhops_al]
              have hcons : (hops1.val.take n_all.val).map UScalar.bv =
                  h0v.bv :: ((hops1.val.take n_all.val).drop 1).map UScalar.bv := by
                rw [← List.map_cons, ← hh0v]
                congr 1
                have h1 : 0 < (hops1.val.take n_all.val).length := by simp; omega
                rw [← List.drop_zero (l := hops1.val.take n_all.val), List.drop_eq_getElem_cons h1,
                  List.getElem_take]
              rw [hcons]
              by_cases he : h0v = src
              · have hst1 : stU.val = 1 := by rw [hstU_val, if_pos he]
                rw [hst1, if_pos (congrArg UScalar.bv he)]
              · have hst0 : stU.val = 0 := by rw [hstU_val, if_neg he]
                have hne_bv : h0v.bv ≠ src.bv := fun h => he (UScalar.eq_of_bv_eq h)
                rw [hst0, if_neg hne_bv, List.drop_zero, ← hcons]
            rw [hgw_eq]
            have hgw_rev : (((hops1.val.take n_all.val).drop stU.val).map UScalar.bv).reverse =
                dst.bv :: (((rev2.val.take n_gw.val).map UScalar.bv).take (n_gw.val - 1)) := by
              apply List.ext_getElem
              · simp [hn_all_le9]; omega
              · intro j hj1 hj2
                rw [List.getElem_reverse]
                cases j with
                | zero =>
                  simp only [List.length_map, List.length_drop, List.length_take, List.getElem_cons_zero,
                    List.getElem_map, List.getElem_drop, List.getElem_take]
                  rw [hdst]; congr 1; congr 1
                  have : min n_all.val hops1.val.length = n_all.val := Nat.min_eq_left (by simp; omega)
                  omega
                | succ j' =>
                  simp only [List.length_map, List.length_drop, List.length_take, List.getElem_cons_succ,
                    List.getElem_take, List.getElem_map, List.getElem_drop]
                  rw [hrev2, List.getElem_set_ne (by omega)]
                  rw [hrev1 j' (by simp at hj2; omega)]
                  congr 1; congr 1
                  have : min n_all.val hops1.val.length = n_all.val := Nat.min_eq_left (by simp; omega)
                  omega
            rw [hgw_rev]
            refine ⟨rfl, ?_⟩
            apply List.ext_getElem
            · simp; omega
            · intro j hj1 hj2
              by_cases hlt : j < n_gw.val - 1
              · rw [List.getElem_append_left (by simp; omega)]
                simp [List.getElem_take, List.getElem_map]
              · have hj_eq : j = n_gw.val - 1 := by simp at hj1; omega
                subst hj_eq
                rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_take, List.length_map, List.getElem_take, List.getElem_map]
                have : min (n_gw.val - 1) (min n_gw.val rev2.val.length) = n_gw.val - 1 := by simp; omega
                simp only [this, Nat.sub_self, List.getElem_cons_zero]
                rw [hrev2, show n_gw.val - 1 = i5.val by omega, List.getElem_set_self]
          refine ⟨hfk_or, hngw_pos, by omega, hv4rt, fun out hout hmem => ?_⟩
          unfold ReturnRouteRule; rw [hd_opts, hos_find, hsrc_dm]
          rcases ht_sr with rfl | rfl
          · have hfk131 : fk = 131#u8 := UScalar.eq_of_val_eq hfk_eq
            simp only [hfk131, ↓reduceIte] at hmem
            exact ⟨hptr_gt, dst.bv, (rev2.val.take n_gw.val).map UScalar.bv, hret_sr, hout, Or.inr hmem⟩
          · have hfk137 : fk = 137#u8 := UScalar.eq_of_val_eq hfk_eq
            simp only [hfk137, show ¬ (137#u8 : U8) = 131#u8 by decide, ↓reduceIte] at hmem
            exact ⟨hptr_gt, dst.bv, (rev2.val.take n_gw.val).map UScalar.bv, hret_sr, hout, Or.inr hmem⟩

private def routeHopsBytes (hops : List U32) : List U8 :=
  (hops.map (fun x => (core.num.U32.to_be_bytes x).val)).flatten

private theorem routeHopsBytes_len (hops : List U32) : (routeHopsBytes hops).length = hops.length * 4 := by
  induction hops with
  | nil => rfl
  | cons a tl ih =>
    simp only [routeHopsBytes, List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h4 : (core.num.U32.to_be_bytes a).val.length = 4 := by simp
    change (core.num.U32.to_be_bytes a).val.length + (routeHopsBytes tl).length = (tl.length + 1) * 4
    omega

private theorem routeHopsBytes_addrList (hops : List U32) :
    addrList (wire (routeHopsBytes hops)) = hops.map UScalar.bv := by
  induction hops with
  | nil => simp [routeHopsBytes, addrList]
  | cons a tl ih =>
    have ha4 : (wire (core.num.U32.to_be_bytes a).val).length = 4 := by
      rw [u32_to_be_bytes_wire]; simp [natBytes]
    have hcat : wire (routeHopsBytes (a :: tl)) =
        wire (core.num.U32.to_be_bytes a).val ++ wire (routeHopsBytes tl) := by
      simp [routeHopsBytes, wire]
    rw [hcat]
    apply List.ext_getElem
    · unfold addrList
      simp only [List.length_map, List.length_range, List.length_append, ha4, wire_length,
        routeHopsBytes_len, List.length_cons]
      omega
    · intro i hi1 hi2
      cases i with
      | zero =>
        simp only [addrList, List.getElem_map, List.getElem_range, Nat.mul_zero, List.getElem_cons_zero]
        apply BitVec.eq_of_toNat_eq
        rw [UScalar.bv_toNat, BitVec.toNat_ofNat]
        have hlt : be32 (wire (core.num.U32.to_be_bytes a).val ++ wire (routeHopsBytes tl)) 0 < 2 ^ 32 :=
          IpLayerWire.beNat_lt _ _ 4
        rw [Nat.mod_eq_of_lt hlt]
        have hba : ∀ k < 4, byteAt (wire (core.num.U32.to_be_bytes a).val ++ wire (routeHopsBytes tl)) k =
            byteAt (natBytes 4 a.val) k := by
          intro k hk
          rw [byteAt_append_left _ _ k (by omega), u32_to_be_bytes_wire]
        unfold be32 beNat; rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        simp only [List.foldl_cons, List.foldl_nil, hba 0 (by omega), hba 1 (by omega),
          hba 2 (by omega), hba 3 (by omega)]
        have := beNat_natBytes 4 a.val
        unfold beNat at this; rw [show List.range 4 = [0, 1, 2, 3] from rfl] at this
        simp only [List.foldl_cons, List.foldl_nil] at this
        rw [this, show (256 ^ 4 : Nat) = 2 ^ 32 from rfl, Nat.mod_eq_of_lt (u32_lt a)]
      | succ j =>
        simp only [addrList, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
        have hj : j < (addrList (wire (routeHopsBytes tl))).length := by
          rw [ih]; simpa using hi2
        have hget : (addrList (wire (routeHopsBytes tl)))[j]'hj = tl[j].bv := by
          have hjt : j < tl.length := by simp only [List.length_cons] at hi2; omega
          have heq' := congrArg (fun l => l[j]?) ih
          rw [List.getElem?_eq_getElem hj, List.getElem?_map, List.getElem?_eq_getElem hjt] at heq'
          exact Option.some.inj heq'
        rw [← hget]; simp only [addrList, List.getElem_map, List.getElem_range]
        congr 1; unfold be32 beNat; rw [show List.range 4 = [0, 1, 2, 3] from rfl]
        have hba : ∀ k < 4, byteAt (wire (core.num.U32.to_be_bytes a).val ++ wire (routeHopsBytes tl)) (4 * (j + 1) + k) =
            byteAt (wire (routeHopsBytes tl)) (4 * j + k) := by
          intro k hk
          unfold byteAt; rw [List.getElem?_append_right (by omega), ha4]; congr 1; omega
        simp only [List.foldl_cons, List.foldl_nil, hba 0 (by omega), hba 1 (by omega),
          hba 2 (by omega), hba 3 (by omega)]

private theorem routeOpts_frame_and_encodes (opt_kind : U8) (hk_sr : opt_kind = 131#u8 ∨ opt_kind = 137#u8)
    (hops : List U32) (hpos : 1 ≤ hops.length) (hle9 : hops.length ≤ 9)
    (z0 z2 z3 z8 c0 c1 : U8) (s dd payload_u8 : List U8)
    (hs : s.length = 4) (hd : dd.length = 4)
    (O : List U8)
    (hO_eq : O = [opt_kind, UScalar.ofNat (3 + hops.length * 4) (by scalar_tac), 4#u8] ++ routeHopsBytes hops ++ [0#u8])
    (h0 : z0.val = 64 + (20 + O.length) / 4)
    (h2 : z2.val * 256 + z3.val = 20 + O.length + payload_u8.length)
    (hc : c0.val * 256 + c1.val =
      Wire.internetChecksum (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 0#u8 0#u8 s dd O)) :
    let H := Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O
    let b := wire H ++ wire payload_u8
    ∃ d, Ipv4Encodes d b ∧ ipv4Meaning b false true = some d ∧
      d.header.ihl.toNat = (20 + O.length) / 4 ∧
      d.header.totalLength.toNat = 20 + O.length + payload_u8.length ∧
      d.header.tos.toNat = 0 ∧ d.header.identification.toNat = 0 ∧
      d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
      d.header.ttl.toNat = z8.val ∧ d.header.protocol.toNat = 1 ∧
      d.header.src.toNat = beNat (wire s) 0 4 ∧ d.header.dst.toNat = beNat (wire dd) 0 4 ∧
      d.payload = wire payload_u8 ∧
      (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) ∈ d.header.options := by
  have hOlen : O.length = 4 + hops.length * 4 := by
    rw [hO_eq]; simp [routeHopsBytes_len]; omega
  have hO_wire : wire O =
      (UInt8.ofBitVec opt_kind.bv) :: (UInt8.ofNat (3 + hops.length * 4)) ::
      ((4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)]) := by
    rw [hO_eq]; simp only [wire, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    congr 1; congr 1
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    unfold UScalar.ofNat UScalar.ofNatCore
    simp only [UInt8.toBitVec_ofNat, BitVec.toNat_ofNat]
  have hk_nat : (UInt8.ofBitVec opt_kind.bv).toNat = opt_kind.val := rfl
  have hlen_nat : (UInt8.ofNat (3 + hops.length * 4) : UInt8).toNat = 3 + hops.length * 4 := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hframe_eq : frameIpv4Options 20 (wire O) =
      { items := [(20, .tlv opt_kind.val (3 + hops.length * 4) ((4 : UInt8) :: wire (routeHopsBytes hops))),
                  (20 + (3 + hops.length * 4), .single 0)],
        error := none, padStart := 20 + (3 + hops.length * 4) + 1, padding := [] } := by
    rw [hO_wire]
    have hne0 : (UInt8.ofBitVec opt_kind.bv).toNat ≠ 0 := by rcases hk_sr with rfl | rfl <;> decide
    have hne1 : (UInt8.ofBitVec opt_kind.bv).toNat ≠ 1 := by rcases hk_sr with rfl | rfl <;> decide
    have hgood : ¬ ((UInt8.ofNat (3 + hops.length * 4) : UInt8).toNat < 2 ∨
        (UInt8.ofNat (3 + hops.length * 4) : UInt8).toNat - 2 >
        ((4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)]).length) := by
      rw [hlen_nat]; simp [wire_length, routeHopsBytes_len]; omega
    rw [Ipv4Options.frame_tlv 20 _ _ _ hne0 hne1 hgood]
    rw [hk_nat, hlen_nat]
    have htake : ((4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)]).take (3 + hops.length * 4 - 2) =
        (4 : UInt8) :: wire (routeHopsBytes hops) := by
      have hlen_l : ((4 : UInt8) :: wire (routeHopsBytes hops)).length = 3 + hops.length * 4 - 2 := by
        simp [wire_length, routeHopsBytes_len]; omega
      rw [show (4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)] =
          ((4 : UInt8) :: wire (routeHopsBytes hops)) ++ [(0 : UInt8)] from rfl]
      rw [← hlen_l, List.take_left]
    have hdrop : ((4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)]).drop (3 + hops.length * 4 - 2) = [(0 : UInt8)] := by
      have hlen_l : ((4 : UInt8) :: wire (routeHopsBytes hops)).length = 3 + hops.length * 4 - 2 := by
        simp [wire_length, routeHopsBytes_len]; omega
      rw [show (4 : UInt8) :: wire (routeHopsBytes hops) ++ [(0 : UInt8)] =
          ((4 : UInt8) :: wire (routeHopsBytes hops)) ++ [(0 : UInt8)] from rfl]
      rw [← hlen_l, List.drop_left]
    rw [htake, hdrop, Ipv4Options.frame0 _ _ _ rfl]
  have hwalk_ok : Ipv4Options.walkOk true false 0 (frameIpv4Options 20 (wire O)).items = true := by
    rw [hframe_eq]
    have htlv_ok : ipv4OptionErrors 20 (.tlv opt_kind.val (3 + hops.length * 4)
        ((4 : UInt8) :: wire (routeHopsBytes hops))) true true = [] := by
      unfold ipv4OptionErrors
      rcases hk_sr with rfl | rfl <;>
        simp only [show (131#u8 : U8).val = 131 by rfl, show (137#u8 : U8).val = 137 by rfl,
          show (131 : Nat) ≠ 68 by decide, show (137 : Nat) ≠ 68 by decide,
          show (131 : Nat) = 131 ∨ (131 : Nat) = 137 ∨ (131 : Nat) = 7 by decide,
          show (137 : Nat) = 131 ∨ (137 : Nat) = 137 ∨ (137 : Nat) = 7 by decide,
          show byteAt ((4 : UInt8) :: wire (routeHopsBytes hops)) 0 = 4 from rfl,
          show ¬ (3 + hops.length * 4 < 3) by omega,
          show ¬ ((3 + hops.length * 4 - 3) % 4 ≠ 0) by omega,
          show ¬ ((4 : Nat) < 4) by decide,
          show ¬ ((4 : Nat) ≥ 4 ∧ 4 ≤ 3 + hops.length * 4 ∧ 4 % 4 ≠ 0) by omega,
          show ¬ ((4 : Nat) ≥ 4 ∧ 4 ≤ 3 + hops.length * 4 ∧ 4 + 3 > 3 + hops.length * 4) by omega,
          true_or, or_true, ↓reduceIte, List.append_nil]
    rcases hk_sr with rfl | rfl <;>
      simp [Ipv4Options.walkOk, Ipv4Options.optBad, Ipv4Options.bitOf, Ipv4Options.onceBad, Ipv4Options.bitNum, htlv_ok, ipv4OptionErrors]
  obtain ⟨d, henc, htos, hid, _, hdf, hmf, hfo, httl, hpr, hsrc, hdst, hpay⟩ :=
    Ipv4Encode.encodes_of z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O
      (wire payload_u8) true false 0 hs hd (by omega) (by omega) h0
      (by simpa [wire_length] using h2) (by decide) (by omega) (fun h => by cases h)
      hc (by change (frameIpv4Options 20 (wire O)).error = none; rw [hframe_eq])
      (by change ∀ k < (frameIpv4Options 20 (wire O)).padding.length, _; rw [hframe_eq]; intro k hk; simp at hk)
      hwalk_ok
  have hmean_true : ipv4Meaning (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) true = some d := by
    change ipv4Meaning (IpCodecWire.octets _ ++ wire payload_u8) true = some d
    exact henc.2.2.2.2
  have hhl_eq : v4HeaderLen (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) = 20 + O.length := by
    unfold v4HeaderLen v4Ihl
    have hb0 : byteAt (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) 0 = z0.val := by
      simp [Ipv4Encode.hdrList, byteAt, wire]
    rw [hb0, h0]; omega
  have htl_eq : v4TotalLength (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) = 20 + O.length + payload_u8.length := by
    have h1 : v4TotalLength (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) =
        (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8).length := henc.2.1.symm
    rw [h1]
    simp only [List.length_append, wire_length, Ipv4Encode.hdrList, List.length_cons, List.length_nil, hs, hd]
  have hslice_O : slice (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) 20 (20 + O.length - 20) = wire O := by
    unfold slice
    have hpre20 : (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8).drop 20 =
        wire O ++ wire payload_u8 := by
      let pre := [z0, 0#u8, z2, z3, 0#u8, 0#u8, 64#u8, 0#u8, z8, 1#u8, c0, c1] ++ s ++ dd
      have hplen : (wire pre).length = 20 := by simp [pre, wire_length, hs, hd]
      have h1 : wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8 =
          wire pre ++ (wire O ++ wire payload_u8) := by
        simp [pre, Ipv4Encode.hdrList, wire, List.append_assoc]
      rw [h1, ← hplen, List.drop_left]
    rw [hpre20, Nat.add_sub_cancel_left]
    rw [show O.length = (wire O).length from (wire_length O).symm, List.take_left]
  have hint_eq : ∀ sendB : Bool,
      interpretAll (frameIpv4Options 20 (wire O)).items sendB true =
      .ok [(20, if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
                else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)),
           (20 + (3 + hops.length * 4), .endOfList)] := by
    intro sendB
    rw [hframe_eq]
    have htlv_ok : ipv4OptionErrors 20 (.tlv opt_kind.val (3 + hops.length * 4)
        ((4 : UInt8) :: wire (routeHopsBytes hops))) sendB true = [] := by
      unfold ipv4OptionErrors
      rcases hk_sr with rfl | rfl <;>
        simp only [show (131#u8 : U8).val = 131 by rfl, show (137#u8 : U8).val = 137 by rfl,
          show (131 : Nat) ≠ 68 by decide, show (137 : Nat) ≠ 68 by decide,
          show (131 : Nat) = 131 ∨ (131 : Nat) = 137 ∨ (131 : Nat) = 7 by decide,
          show (137 : Nat) = 131 ∨ (137 : Nat) = 137 ∨ (137 : Nat) = 7 by decide,
          show byteAt ((4 : UInt8) :: wire (routeHopsBytes hops)) 0 = 4 from rfl,
          show ¬ (3 + hops.length * 4 < 3) by omega,
          show ¬ ((3 + hops.length * 4 - 3) % 4 ≠ 0) by omega,
          show ¬ ((4 : Nat) < 4) by decide,
          show ¬ ((4 : Nat) ≥ 4 ∧ 4 ≤ 3 + hops.length * 4 ∧ 4 % 4 ≠ 0) by omega,
          show ¬ ((4 : Nat) ≥ 4 ∧ 4 ≤ 3 + hops.length * 4 ∧ 4 + 3 > 3 + hops.length * 4) by omega,
          true_or, or_true, ↓reduceIte, List.append_nil]
    have hdec : decodeIpv4Option (.tlv opt_kind.val (3 + hops.length * 4)
        ((4 : UInt8) :: wire (routeHopsBytes hops))) =
        (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
         else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) := by
      unfold decodeIpv4Option
      rcases hk_sr with rfl | rfl <;>
        simp [routeHopsBytes_addrList, show byteAt ((4 : UInt8) :: wire (routeHopsBytes hops)) 0 = 4 from rfl]
    simp [interpretAll, interpretIpv4Option, htlv_ok, ipv4OptionErrors, hdec, decodeIpv4Option,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hmean_false : ipv4Meaning (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) false true = some d := by
    rw [← hmean_true]
    unfold ipv4Meaning; dsimp only
    rw [hhl_eq, hslice_O, hint_eq false, hint_eq true]
  have hfields_extra : d.header.ihl.toNat = (20 + O.length) / 4 ∧
      d.header.totalLength.toNat = 20 + O.length + payload_u8.length ∧
      (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) ∈ d.header.options := by
    unfold ipv4Meaning at hmean_true; dsimp only at hmean_true
    rw [hhl_eq, htl_eq, hslice_O, hint_eq true] at hmean_true
    split at hmean_true
    · injection hmean_true with hd_eq; subst hd_eq
      refine ⟨?_, ?_, List.mem_cons_self⟩
      · simp only [BitVec.toNat_ofNat]
        have : v4Ihl (wire (Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 z8 1#u8 c0 c1 s dd O) ++ wire payload_u8) = (20 + O.length) / 4 := by
          unfold v4HeaderLen at hhl_eq; omega
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      · simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := u8_lt z2; have := u8_lt z3; omega)
    · cases hmean_true
  exact ⟨d, henc, hmean_false, hfields_extra.1, hfields_extra.2.1, htos, hid, hdf, hmf, hfo,
    httl, hpr,
    by rw [hsrc]; rfl, by rw [hdst]; rfl, hpay, hfields_extra.2.2⟩

private theorem send_echo_with_route_loop_spec (a : Std.Array U32 9#usize) (cnt : Usize)
    (hcnt : cnt.val ≤ 9) :
    ∀ (n : Nat) (k : Usize) (out : Slice U8), cnt.val - k.val ≤ n →
      23 + cnt.val * 4 ≤ out.length →
      v4.send_echo_with_route_loop a cnt out k ⦃ out' =>
        out'.length = out.length ∧
        out'.val.take (23 + k.val * 4) = out.val.take (23 + k.val * 4) ∧
        out'.val.drop (23 + cnt.val * 4) = out.val.drop (23 + cnt.val * 4) ∧
        out'.val.slice (23 + k.val * 4) (23 + cnt.val * 4) = routeHopsBytes ((a.val.take cnt.val).drop k.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k out hk hlen
    rw [v4.send_echo_with_route_loop]
    have hge : ¬ (k < cnt) := by scalar_tac
    simp only [hge, ↓reduceIte]
    rw [WP.spec_ok]
    have hkeq : k.val ≥ cnt.val := by scalar_tac
    have hdrop : (a.val.take cnt.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp; omega
    refine ⟨rfl, rfl, rfl, ?_⟩
    rw [hdrop]; unfold List.slice routeHopsBytes; simp [show 23 + cnt.val * 4 - (23 + k.val * 4) = 0 by omega]
  | succ n ih =>
    intro k out hk hlen
    rw [v4.send_echo_with_route_loop]
    by_cases hlt : k < cnt
    · simp only [hlt, ↓reduceIte]
      have hkv : k.val < cnt.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨off, hoff⟩
      step as ⟨i2, hi2⟩
      obtain ⟨⟨s, back⟩, hmut, hsv, hsl, hback⟩ := ok_of_spec (show
          core.slice.index.SliceIndexRangeUsizeSlice.index_mut
            { start := off, «end» := i2 } out ⦃ r =>
            r.1.val = out.val.slice off.val i2.val ∧ r.1.length = i2.val - off.val ∧
            ∀ s', (r.2 s').val = out.val.setSlice! off.val s'.val ⦄ by
        step as ⟨s, hs, hsl, hbk⟩; exact ⟨hs, hsl, fun s' => by rw [hbk s', Slice.setSlice!_val]⟩)
      rw [hmut, bind_ok]
      step with Array.index_usize_spec a k (by scalar_tac) as ⟨ak, hak⟩
      simp only [lift, bind_ok]
      obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (show
          core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice (core.num.U32.to_be_bytes ak)) ⦃ s2 =>
            s2.val = (core.num.U32.to_be_bytes ak).val ⦄ by
        step as ⟨s2, hs2⟩; rw [hs2]; simp [Array.to_slice])
      rw [hs2, bind_ok]
      step as ⟨k1, hk1⟩
      let out1 := back s2
      have hout1_v : out1.val = out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val := by
        rw [hback, hs2v]
      have hout1_len : out1.length = out.length := by
        show out1.val.length = out.val.length; rw [hout1_v, List.length_setSlice!]
      have h4ak : (core.num.U32.to_be_bytes ak).val.length = 4 := by simp
      have htake1 : out1.val.take (23 + k.val * 4) = out.val.take (23 + k.val * 4) := by
        rw [hout1_v]; apply List.ext_getElem
        · simp [List.length_setSlice!]
        · intro j hj1 hj2
          rw [List.getElem_take, List.getElem_take]
          have hj_lt : j < off.val := by simp at hj1; omega
          have := List.setSlice!_getElem?_prefix out.val (core.num.U32.to_be_bytes ak).val off.val j hj_lt
          rw [List.getElem?_eq_getElem (by rw [List.length_setSlice!]; simp at hj1; omega),
              List.getElem?_eq_getElem (by simp at hj2; omega)] at this
          exact Option.some.inj this
      have hslice_ak : out1.val.slice (23 + k.val * 4) (23 + k1.val * 4) = (core.num.U32.to_be_bytes ak).val := by
        rw [hout1_v]; apply List.ext_getElem
        · simp [List.slice_length, List.length_setSlice!, h4ak]; simp only [Slice.length] at hlen; omega
        · intro j hj1 hj2
          have hj4 : j < 4 := by simpa [h4ak] using hj2
          have hget : (out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val)[off.val + j]? =
              (core.num.U32.to_be_bytes ak).val[j]? := by
            rw [List.setSlice!_getElem?_middle out.val (core.num.U32.to_be_bytes ak).val off.val (off.val + j)
              ⟨by omega, by omega, by simp only [Slice.length] at hlen; omega⟩]
            simp
          have h1 : (out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val).slice (23 + k.val * 4) (23 + k1.val * 4)
              = (out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val).slice off.val (off.val + 4) := by
            congr 1 <;> omega
          have hgs := List.getElem?_slice off.val (off.val + 4) j
            (out.val.setSlice! off.val (core.num.U32.to_be_bytes ak).val)
            ⟨by rw [List.length_setSlice!]; simp only [Slice.length] at hlen; omega, by omega⟩
          rw [← h1, List.getElem?_eq_getElem hj1] at hgs
          exact Option.some.inj (hgs.trans (hget.trans (List.getElem?_eq_getElem hj2)))
      have hdrop1 : out1.val.drop (23 + cnt.val * 4) = out.val.drop (23 + cnt.val * 4) := by
        rw [hout1_v]; apply List.ext_getElem
        · simp [List.length_setSlice!]
        · intro j hj1 hj2
          rw [List.getElem_drop, List.getElem_drop]
          have := List.setSlice!_getElem?_suffix out.val (core.num.U32.to_be_bytes ak).val off.val
            (23 + cnt.val * 4 + j) (by omega)
          rw [List.getElem?_eq_getElem (by rw [List.length_setSlice!]; simp at hj1; omega),
              List.getElem?_eq_getElem (by simp at hj2; omega)] at this
          exact Option.some.inj this
      apply WP.spec_mono (ih k1 out1 (by omega) (by rw [hout1_len]; exact hlen))
      intro out' ⟨hlen', htk', hdr', hsl'⟩
      refine ⟨hlen'.trans hout1_len, ?_, hdr'.trans hdrop1, ?_⟩
      · have : out'.val.take (23 + k.val * 4) = (out'.val.take (23 + k1.val * 4)).take (23 + k.val * 4) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [this, htk', List.take_take, Nat.min_eq_left (by omega), htake1]
      · have hsplit : out'.val.slice (23 + k.val * 4) (23 + cnt.val * 4) =
            out'.val.slice (23 + k.val * 4) (23 + k1.val * 4) ++ out'.val.slice (23 + k1.val * 4) (23 + cnt.val * 4) := by
          unfold List.slice
          have hk1_v : k1.val = k.val + 1 := by omega
          have h1 : out'.val.drop (23 + k.val * 4) =
              (out'.val.drop (23 + k.val * 4)).take (23 + k1.val * 4 - (23 + k.val * 4)) ++
              (out'.val.drop (23 + k.val * 4)).drop (23 + k1.val * 4 - (23 + k.val * 4)) :=
            (List.take_append_drop _ _).symm
          conv_lhs => rw [h1]
          rw [List.take_append, List.take_take, Nat.min_eq_right (by omega), List.drop_drop]
          have hl : ((out'.val.drop (23 + k.val * 4)).take (23 + k1.val * 4 - (23 + k.val * 4))).length =
              23 + k1.val * 4 - (23 + k.val * 4) := by
            rw [List.length_take, List.length_drop]; simp only [Slice.length] at hlen hlen' hout1_len; omega
          rw [hl]
          have hsub_eq : 23 + cnt.val * 4 - (23 + k.val * 4) - (23 + k1.val * 4 - (23 + k.val * 4)) =
              23 + cnt.val * 4 - (23 + k1.val * 4) := by omega
          have hadd_eq : 23 + k.val * 4 + (23 + k1.val * 4 - (23 + k.val * 4)) = 23 + k1.val * 4 := by omega
          rw [hsub_eq, hadd_eq]
        have hsl_head : out'.val.slice (23 + k.val * 4) (23 + k1.val * 4) = (core.num.U32.to_be_bytes ak).val := by
          rw [← hslice_ak]; unfold List.slice
          rw [show 23 + k1.val * 4 - (23 + k.val * 4) = 23 + k1.val * 4 - (23 + k.val * 4) from rfl,
              ← List.drop_take, ← List.drop_take, htk']
        have hdrop_a : (a.val.take cnt.val).drop k.val = ak :: (a.val.take cnt.val).drop k1.val := by
          have hklt_t : k.val < (a.val.take cnt.val).length := by simp; omega
          rw [List.drop_eq_getElem_cons hklt_t, List.getElem_take, ← hak, hk1]
        rw [hsplit, hsl_head, hsl', hdrop_a]
        simp [routeHopsBytes]
    · simp only [hlt, ↓reduceIte]
      rw [WP.spec_ok]
      have hge : cnt.val ≤ k.val := by scalar_tac
      have hdrop : (a.val.take cnt.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp; omega
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [hdrop]; unfold List.slice routeHopsBytes; simp [show 23 + cnt.val * 4 - (23 + k.val * 4) = 0 by omega]

/-- Pure ICMPv4 Echo Reply payload bytes (`Icmp4Encodes`). -/
private theorem echo_reply_payload_exists (id sq : BitVec 16) (pay : Bytes) :
    ∃ m : List U8, m.length = 8 + pay.length ∧ Icmp4Encodes (.echoReply 0 id sq pay) (wire m) := by
  let raw : List U8 :=
    [0#u8, 0#u8, 0#u8, 0#u8,
     Wire.byte (id.toNat / 256), Wire.byte id.toNat,
     Wire.byte (sq.toNat / 256), Wire.byte sq.toNat] ++
    pay.map (fun b => (⟨b.toBitVec⟩ : U8))
  let csum : Nat := Wire.internetChecksum raw
  let m : List U8 :=
    [0#u8, 0#u8, Wire.byte (csum / 256), Wire.byte csum,
     Wire.byte (id.toNat / 256), Wire.byte id.toNat,
     Wire.byte (sq.toNat / 256), Wire.byte sq.toNat] ++
    pay.map (fun b => (⟨b.toBitVec⟩ : U8))
  refine ⟨m, by dsimp only [m]; simp; omega, ?_⟩
  have hdrop8 : (wire m).drop 8 = pay := by
    let hd8 : List U8 := [0#u8, 0#u8, Wire.byte (csum / 256), Wire.byte csum,
      Wire.byte (id.toNat / 256), Wire.byte id.toNat, Wire.byte (sq.toNat / 256), Wire.byte sq.toNat]
    have hhd_len : (wire hd8).length = 8 := by simp [hd8, wire]
    have h1 : wire m = wire hd8 ++ pay.map (fun b => UInt8.ofBitVec b.toBitVec) := by
      dsimp only [m, hd8]; simp only [wire, List.map_append, List.map_cons, List.map_nil, List.map_map,
        List.cons_append, List.nil_append]
    rw [h1, ← hhd_len, List.drop_left]
    conv_rhs => rw [← List.map_id pay]
    congr 1; funext b; exact UInt8.ofBitVec_toBitVec b
  have hlen : (wire m).length = 8 + pay.length := by dsimp only [m]; simp [wire]; omega
  have hb0 : byteAt (wire m) 0 = 0 := rfl
  have hb1 : byteAt (wire m) 1 = 0 := rfl
  have hbe4 : be16 (wire m) 4 = id.toNat := by
    unfold be16 beNat; rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
      show byteAt (wire m) 4 = (Wire.byte (id.toNat / 256)).val from rfl,
      show byteAt (wire m) 5 = (Wire.byte id.toNat).val from rfl, Wire.byte_val]
    have := id.isLt; omega
  have hbe6 : be16 (wire m) 6 = sq.toNat := by
    unfold be16 beNat; rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
      show byteAt (wire m) 6 = (Wire.byte (sq.toNat / 256)).val from rfl,
      show byteAt (wire m) 7 = (Wire.byte sq.toNat).val from rfl, Wire.byte_val]
    have := sq.isLt; omega
  have hraw_eq : overwrite (wire m) 2 [0, 0] = wire raw := by
    simp [overwrite, m, raw, wire]
  have htoW : toWire (wire raw) = raw := by
    change toWire (IpCodecWire.octets raw) = raw
    exact IpCodecWire.toWire_octets raw
  have hwith : withChecksum (wire m) 2 = wire m := by
    unfold withChecksum
    rw [hraw_eq]; dsimp only; rw [htoW]
    have hnat2 : natBytes 2 csum = [UInt8.ofBitVec (Wire.byte (csum / 256)).bv, UInt8.ofBitVec (Wire.byte csum).bv] := by
      have hlt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum raw); omega
      unfold natBytes; rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil]
      congr 1
      · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp only [Nat.reduceSub, Nat.pow_one, UInt8.toBitVec_ofBitVec, UScalar.bv_toNat, Wire.byte_val, UInt8.toBitVec_ofNat, BitVec.toNat_ofNat]
        omega
      · congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp only [Nat.reduceSub, Nat.pow_zero, Nat.div_one, UInt8.toBitVec_ofBitVec, UScalar.bv_toNat, Wire.byte_val, UInt8.toBitVec_ofNat, BitVec.toNat_ofNat]
        omega
    rw [show Wire.internetChecksum raw = csum from rfl, hnat2]
    simp [overwrite, m, raw, wire]
  have hcv : ChecksumVerifies (wire m) :=
    IcmpWrite.checksum_verifies_of_withChecksum (wire m) 2 rfl (by omega) hwith.symm
  have hmean_er : icmp4Meaning (wire m) = some (.echoReply 0 id sq pay) := by
    unfold icmp4Meaning icmpType icmpCode; dsimp only; rw [hb0, hb1]
    rw [show icmp4MinLength 0 = 8 by decide]
    simp only [show ¬ (wire m).length < 8 by omega, ↓reduceIte, hbe4, hbe6, hdrop8, Option.some.injEq]
    have hid_bv : BitVec.ofNat 16 id.toNat = id := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt id.isLt])
    have hsq_bv : BitVec.ofNat 16 sq.toNat = sq := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sq.isLt])
    rw [hid_bv, hsq_bv]; rfl
  have hunused : ∀ k ∈ icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)), byteAt (wire m) k = 0 := by
    intro k hk
    have : icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)) = [] := by
      unfold icmp4UnusedOctets icmpType icmpCode; rw [hb0, hb1]; rfl
    rw [this] at hk; cases hk
  refine ⟨?_, hmean_er, hwith.symm, hunused, trivial, trivial⟩
  · intro e he
    cases e with
    | truncated =>
      unfold Icmp4HasError icmpType at he; rw [hb0, hlen] at he
      rw [show icmp4MinLength 0 = 8 by decide] at he
      omega
    | badChecksum => exact he.2 hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [hb0] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes at he; rw [hb0, hb1] at he; simp at he
    | shortQuote => unfold Icmp4HasError icmpType at he; rw [hb0] at he; simp at he

/-- Pure witness `Ipv4Datagram` for a direct ICMPv4 Echo Reply (used when
`hop4For = none`, so `Answer4` takes its `owe = [] ∧ ¬ ∃ hop, FirstHop` branch). -/
private theorem direct_echo_reply_witness (from_ to_ : U32) (ttl : U8)
    (id sq : BitVec 16) (pay : Bytes) (htot : 28 + pay.length ≤ 65535) :
    ∃ out b, Ipv4Encodes out b ∧ Ipv4Whole out ∧
      out.header.ihl.toNat = 5 ∧ out.header.totalLength.toNat = 28 + pay.length ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = ttl.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = to_.bv ∧
      Icmp4Encodes (.echoReply 0 id sq pay) out.payload := by
  obtain ⟨m, hmlen, hmenc⟩ := echo_reply_payload_exists id sq pay
  let tot : Nat := 28 + pay.length
  let s : List U8 := (core.num.U32.to_be_bytes from_).val
  let dd : List U8 := (core.num.U32.to_be_bytes to_).val
  let H := Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 0#u8 0#u8 s dd []
  let csum : Nat := Wire.internetChecksum H
  have hcsum_lt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum H); omega
  obtain ⟨d, henc, htos, _, _, _, hmf, hfo, httl, hpr, hsrc, hdst, hpay⟩ :=
    Ipv4Encode.encodes_of 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (csum / 256)) (Wire.byte csum) s dd []
      (wire m) true false 0 (by simp [s]) (by simp [dd]) (by simp) (by simp) (by decide)
      (by simp only [Wire.byte_val, wire_length, hmlen, List.length_nil, Nat.add_zero]; dsimp only [tot]; omega)
      (by decide) (by omega) (fun h => by cases h)
      (by simp only [Wire.byte_val]; change (csum / 256) % 256 * 256 + csum % 256 = csum; omega)
      (by simp [frameIpv4Options]) (by intro k hk; simp [frameIpv4Options] at hk)
      (by simp [frameIpv4Options, Ipv4Options.walkOk])
  have hbe_s : beNat (wire s) 0 4 = from_.val := by
    simp only [s, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt from_)
  have hbe_d : beNat (wire dd) 0 4 = to_.val := by
    simp only [dd, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt to_)
  have hmf_f := Ipv4Write.meaning_fields henc.2.2.2.2
  let bout := wire (Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (csum / 256)) (Wire.byte csum) s dd []) ++ wire m
  have hihl5 : d.header.ihl.toNat = 5 := by
    rw [hmf_f.1, BitVec.toNat_ofNat]
    have : v4Ihl bout = 5 := by unfold v4Ihl bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
    change v4Ihl bout % 2 ^ 4 = 5
    rw [this]
  have htl_eq : d.header.totalLength.toNat = 28 + pay.length := by
    rw [hmf_f.2.1, BitVec.toNat_ofNat]
    change v4TotalLength bout % 2 ^ 16 = 28 + pay.length
    have h1 : v4TotalLength bout = bout.length := henc.2.1.symm
    have hblen : bout.length = 28 + pay.length := by
      simp only [bout, List.length_append, wire_length, Ipv4Encode.hdrList, List.length_cons, List.length_nil,
        show s.length = 4 by simp [s], show dd.length = 4 by simp [dd], hmlen]
      omega
    rw [h1, hblen]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨d, bout, henc, ⟨hfo, hmf⟩, hihl5, htl_eq, htos, httl, hpr,
    BitVec.eq_of_toNat_eq (by rw [hsrc]; change beNat (wire s) 0 4 = from_.val; exact hbe_s),
    BitVec.eq_of_toNat_eq (by rw [hdst]; change beNat (wire dd) 0 4 = to_.val; exact hbe_d),
    by rw [hpay]; exact hmenc⟩

/-- Pure witness `Ipv4Datagram` for a source-routed ICMPv4 Echo Reply (used when
`hop4For = none`). -/
private theorem route_echo_reply_witness (from_ : U32) (opt_kind : U8)
    (hk_sr : opt_kind = 131#u8 ∨ opt_kind = 137#u8) (dst : U32) (hops : List U32)
    (hpos : 1 ≤ hops.length) (hle9 : hops.length ≤ 9) (ttl : U8)
    (id sq : BitVec 16) (pay : Bytes) (htot : 20 + (4 + hops.length * 4) + 8 + pay.length ≤ 65535) :
    ∃ out b, Ipv4Encodes out b ∧ Ipv4Whole out ∧
      out.header.ihl.toNat = (20 + (4 + hops.length * 4)) / 4 ∧
      out.header.totalLength.toNat = 20 + (4 + hops.length * 4) + 8 + pay.length ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = ttl.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = dst.bv ∧
      Icmp4Encodes (.echoReply 0 id sq pay) out.payload ∧
      (if opt_kind = 131#u8 then Ipv4Option.looseSourceRoute 4 (hops.map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 (hops.map UScalar.bv)) ∈ out.header.options := by
  obtain ⟨m, hmlen, hmenc⟩ := echo_reply_payload_exists id sq pay
  let O : List U8 := [opt_kind, UScalar.ofNat (3 + hops.length * 4) (by scalar_tac), 4#u8] ++ routeHopsBytes hops ++ [0#u8]
  have hOlen : O.length = 4 + hops.length * 4 := by simp [O, routeHopsBytes_len]; omega
  let tot : Nat := 20 + O.length + (8 + pay.length)
  let s : List U8 := (core.num.U32.to_be_bytes from_).val
  let dd : List U8 := (core.num.U32.to_be_bytes dst).val
  let z0 : U8 := UScalar.ofNat (64 + (20 + O.length) / 4) (by scalar_tac)
  let H := Ipv4Encode.hdrList z0 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 0#u8 0#u8 s dd O
  let csum : Nat := Wire.internetChecksum H
  have hcsum_lt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum H); omega
  obtain ⟨d, henc, _, hihl, htl, htos, _, _, hmf, hfo, httl, hpr, hsrc, hdst, hpay, hopt_mem⟩ :=
    routeOpts_frame_and_encodes opt_kind hk_sr hops hpos hle9 z0 (Wire.byte (tot / 256)) (Wire.byte tot)
      ttl (Wire.byte (csum / 256)) (Wire.byte csum) s dd m (by simp [s]) (by simp [dd]) O rfl
      (by simp [z0]) (by simp only [Wire.byte_val, hmlen]; dsimp only [tot]; omega)
      (by simp only [Wire.byte_val]; change (csum / 256) % 256 * 256 + csum % 256 = csum; omega)
  have hbe_s : beNat (wire s) 0 4 = from_.val := by
    simp only [s, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt from_)
  have hbe_d : beNat (wire dd) 0 4 = dst.val := by
    simp only [dd, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt dst)
  exact ⟨d, _, henc, ⟨hfo, hmf⟩, by rw [hihl, hOlen], by rw [htl, hOlen, hmlen]; omega,
    htos, httl, hpr, BitVec.eq_of_toNat_eq (by rw [hsrc, hbe_s]; rfl),
    BitVec.eq_of_toNat_eq (by rw [hdst, hbe_d]; rfl), by rw [hpay]; exact hmenc, hopt_mem⟩

private theorem send_echo_with_route_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (from_ : U32) (route : v4.ReturnRoute)
    (hk_sr : route.opt_kind = 131#u8 ∨ route.opt_kind = 137#u8)
    (hcnt_pos : 1 ≤ route.count.val) (hcnt_le9 : route.count.val ≤ 9)
    (request : fictionet_proto_ip.icmp.Echo) (data : Slice U8) :
    let hdr_len := 20 + (4 + route.count.val * 4)
    let room := c.mtu.val - hdr_len - 8
    ∃ h', v4.send_echo_with_route mem s.host from_ route request data = ok h' ∧
      h'.limit.last = s.host.limit.last ∧ h'.now = s.host.now ∧
      ((hop4For c e4 (redirOf s.host) from_ route.dst 0#u8 = none ∧ h' = s.host) ∨
       (0 < s.host.icmp.len.val ∧ h' = s.host) ∨
       (∃ nh f out pay_w,
          hop4For c e4 (redirOf s.host) from_ route.dst 0#u8 = some nh ∧
          f.bytes.length ≤ c.mtu.val ∧
          f.nextHop = natBytes 4 nh.val ∧
          Carries4 out f ∧ Ipv4Whole out ∧
          out.header.ihl.toNat = hdr_len / 4 ∧
          out.header.tos.toNat = 0 ∧
          out.header.totalLength.toNat = hdr_len + 8 + pay_w.length ∧
          out.header.ttl.toNat = c.hop_limit.val ∧
          out.header.protocol.toNat = 1 ∧
          out.header.src = from_.bv ∧ out.header.dst = route.dst.bv ∧
          Icmp4Encodes (.echoReply 0 request.identifier.bv request.sequence.bv pay_w) out.payload ∧
          (if data.length ≤ room then pay_w = wire data.val
           else pay_w <+: wire data.val ∧ pay_w.length = room) ∧
          (if route.opt_kind = 131#u8
           then Ipv4Option.looseSourceRoute 4 ((route.hops.val.take route.count.val).map UScalar.bv)
           else Ipv4Option.strictSourceRoute 4 ((route.hops.val.take route.count.val).map UScalar.bv)) ∈ out.header.options ∧
          OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f)))) := by
  intro hdr_len room
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hmtu := hostOf_mtu4_ge_576 hinv.cfgOk
  have hicmp_sz := hinv.icmpSize
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  obtain ⟨i_c4, hi_c4, hi_c4v⟩ := ok_of_spec (Usize.mul_spec (x := route.count) (y := 4#usize) (by scalar_tac))
  obtain ⟨opt_len, hopt_len, hopt_lenv⟩ := ok_of_spec (Usize.add_spec (x := 4#usize) (y := i_c4) (by scalar_tac))
  obtain ⟨hl_u, hhl_u, hhl_uv⟩ := ok_of_spec (Usize.add_spec (x := v4.HEADER) (y := opt_len) (by scalar_tac))
  have hhl_eq : hl_u.val = hdr_len := by dsimp only [hdr_len]; rw [hhl_uv, hopt_lenv, hi_c4v, hhdr4]; rfl
  obtain ⟨ohop, hohop, hohop_eq⟩ := ok_of_spec
    (next_hop4_for_spec mem s.host s4 hs4 hs4le hinv.defaults.2.1 from_ route.dst 0#u8)
  rw [hinv.cfgEq, hs4eq] at hohop_eq
  cases hhop_case : hop4For c e4 (redirOf s.host) from_ route.dst 0#u8 with
  | none =>
    rw [hhop_case] at hohop_eq; subst hohop_eq
    refine ⟨s.host, ?_, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    unfold v4.send_echo_with_route
    simp only [hi_c4, hopt_len, hhl_u, hohop, bind_ok]; rfl
  | some nh =>
    rw [hhop_case] at hohop_eq; subst hohop_eq
    have hpmax1 : (UScalar.cast .Usize s.host.payload_max.1 : Usize).val = c.mtu.val - 20 := by
      rw [UScalar.cast_val_eq, hinv.pmax.1]
      have hnb : 65536 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq with
        | inl h => simp [UScalarTy.numBits, h]
        | inr h => simp [UScalarTy.numBits, h]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨mtu_cap, hmtu_cap, hmtu_capv⟩ := ok_of_spec
      (Usize.add_spec (x := UScalar.cast .Usize s.host.payload_max.1) (y := v4.HEADER) (by scalar_tac))
    have hmtu_cap_eq : mtu_cap.val = c.mtu.val := by rw [hmtu_capv, hpmax1, hhdr4]; change c.mtu.val - 20 + 20 = c.mtu.val; omega
    let capU : Usize := if mtu_cap < s.host.icmp.size then mtu_cap else s.host.icmp.size
    have hcap_op : (if mtu_cap < s.host.icmp.size then ok mtu_cap else ok s.host.icmp.size) = ok capU := by
      dsimp only [capU]; split_ifs <;> rfl
    have hcap_eq : capU.val = c.mtu.val := by
      dsimp only [capU]; split_ifs with hlt
      · exact hmtu_cap_eq
      · have : s.host.icmp.size.val ≤ mtu_cap.val := by scalar_tac
        omega
    obtain ⟨hl8, hhl8, hhl8v⟩ := ok_of_spec (Usize.add_spec (x := hl_u) (y := 8#usize) (by scalar_tac))
    have hnot_lt_hl8 : ¬ (capU < hl8) := by
      show ¬ (capU.val < hl8.val); rw [hcap_eq, hhl8v, hhl_eq]; dsimp only [hdr_len]; change ¬ (c.mtu.val < (20 + (4 + route.count.val * 4)) + 8); omega
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.sub_spec (x := capU) (y := hl_u) (by rw [hcap_eq, hhl_eq]; dsimp only [hdr_len]; omega))
    obtain ⟨roomU, hroomU, hroomUv⟩ := ok_of_spec (Usize.sub_spec (x := i4) (y := 8#usize) (by rw [hi4v.1, hcap_eq, hhl_eq]; dsimp only [hdr_len]; change 8 ≤ c.mtu.val - (20 + (4 + route.count.val * 4)); omega))
    have hroom_eq : roomU.val = room := by dsimp only [room, hdr_len] at hhl_eq ⊢; rw [hroomUv.1, hi4v.1, hcap_eq, hhl_eq]; rfl
    obtain ⟨pay, hpay_op, hpay_le, hpay_rel⟩ :
        ∃ pay : Slice U8,
          (if Slice.len data > roomU then
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU }
           else ok data) = ok pay ∧
          pay.length ≤ room ∧
          (if data.length ≤ room then wire pay.val = wire data.val
           else wire pay.val <+: wire data.val ∧ pay.length = room) := by
      by_cases hgt : Slice.len data > roomU
      · have hgt' : room < data.length := by
          have : roomU.val < (Slice.len data).val := hgt
          simpa [Slice.len, Slice.length, hroom_eq] using this
        obtain ⟨d1, hd1, hd1_eq, hd1_len⟩ := ok_of_spec (show
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
              { «end» := roomU } ⦃ sl => sl.val = data.val.slice 0 roomU.val ∧ sl.length = roomU.val ⦄ by
          step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
        refine ⟨d1, by simp only [hgt, ↓reduceIte, hd1], by omega, ?_⟩
        simp only [show ¬ data.length ≤ room by omega, ↓reduceIte]
        refine ⟨?_, by omega⟩
        rw [hd1_eq, List.slice, List.drop_zero, wire_take]; exact List.take_prefix _ _
      · have hle' : data.length ≤ room := by
          have : ¬ (roomU.val < (Slice.len data).val) := hgt
          change ¬ roomU.val < data.length at this; omega
        exact ⟨data, by simp only [hgt, ↓reduceIte], hle', by simp only [hle', ↓reduceIte]⟩
    obtain ⟨totU, htotU, htotUv⟩ := ok_of_spec (Usize.add_spec (x := hl8) (y := Slice.len pay) (by
      have hmtu_hi := (hostOf_mtu4_ge_576 hinv.cfgOk).2
      have : hl8.val + (Slice.len pay).val ≤ 65535 := by
        rw [hhl8v, hhl_eq]; dsimp only [room, hdr_len] at hpay_le ⊢; simp only [Slice.len, Slice.length]; omega
      scalar_tac))
    have htot_eq : totU.val = hdr_len + 8 + pay.length := by
      rw [htotUv, hhl8v, hhl_eq]; rfl
    have htot_le_mtu : totU.val ≤ c.mtu.val := by rw [htot_eq]; dsimp only [room, hdr_len] at hpay_le ⊢; omega
    by_cases hfull : s.host.icmp.len.val = s.host.icmp.count.val
    · obtain ⟨slot_back, hslot_op, hback_eq⟩ :=
        IpLayerQueue.slot_full mem s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hfull
      refine ⟨s.host, ?_, rfl, rfl, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
      unfold v4.send_echo_with_route
      rcases hpm : s.host.payload_max with ⟨p4, p6⟩
      rw [hpm] at hmtu_cap
      simp only [hi_c4, hopt_len, hhl_u, hohop, lift, bind_ok, hmtu_cap, hcap_op, hhl8,
        hnot_lt_hl8, ↓reduceIte, hi4, hroomU, hpay_op, htotU, hslot_op, hback_eq]
    · have hlt_cnt : s.host.icmp.len.val < s.host.icmp.count.val := by
        have := hinv.owed.2.2.1; omega
      obtain ⟨place, slot_back, hslot_op, hplen, hback_all⟩ :=
        IpLayerQueue.slot_push mem hinv.memLaws s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hlt_cnt
      have hnot_gt_pl : ¬ (totU > Slice.len place) := by
        show ¬ (totU.val > place.length); omega
      obtain ⟨⟨out0, back0⟩, hmut0, _, hout0_len, hback0⟩ := ok_of_spec (show
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) place
            { «end» := totU } ⦃ r =>
            r.1.val = place.val.slice 0 totU.val ∧ r.1.length = totU.val ∧
            ∀ s', (r.2 s').val = place.val.setSlice! 0 s'.val ⦄ by
        step as ⟨s', hs', hsl', hbk⟩; exact ⟨hs', hsl', fun t => hbk t⟩)
      obtain ⟨⟨s_pay, back1⟩, hmut1, _, hs_pay_len, hback1⟩ := ok_of_spec (show
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out0
            { start := hl8 } ⦃ r =>
            r.1.val = out0.val.drop hl8.val ∧ r.1.length = out0.length - hl8.val ∧
            ∀ s', (r.2 s').val = out0.val.setSlice! hl8.val s'.val ⦄ by
        step as ⟨s', hs', hsl', hbk⟩; exact ⟨hs', hsl', fun t => hbk t⟩)
      have hsp_eq_pay : s_pay.length = pay.length := by
        rw [hs_pay_len, hout0_len, htot_eq, hhl8v, hhl_eq]; omega
      obtain ⟨s_pay1, hcopy1, hs_pay1_v⟩ := ok_of_spec (show
          core.slice.Slice.copy_from_slice core.marker.CopyU8 s_pay pay ⦃ r => r.val = pay.val ⦄ by
        step as ⟨r, hr⟩; exact congrArg Slice.val hr)
      let out1 := back1 s_pay1
      have hout1_len : out1.length = totU.val := by
        show out1.val.length = totU.val; rw [hback1, List.length_setSlice!]; exact hout0_len
      have hout1_drop_hl8 : out1.val.drop hl8.val = pay.val := by
        rw [hback1, hs_pay1_v]
        have h1 : pay.val.length = totU.val - hl8.val := by simp [Slice.length] at htotUv ⊢; omega
        have h2 : out0.val.length = totU.val := hout0_len
        rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨⟨s2, back2⟩, hmut2, hs2_v, hs2_len, hback2⟩ := ok_of_spec (show
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1
            { start := hl_u } ⦃ r =>
            r.1.val = out1.val.drop hl_u.val ∧ r.1.length = out1.length - hl_u.val ∧
            ∀ s', (r.2 s').val = out1.val.setSlice! hl_u.val s'.val ⦄ by
        step as ⟨s', hs', hsl', hbk⟩; exact ⟨hs', hsl', fun t => hbk t⟩)
      have hs2_len_eq : s2.length = 8 + pay.length := by rw [hs2_len, hout1_len]; omega
      have hs2_drop8 : s2.val.drop 8 = pay.val := by
        rw [hs2_v, List.drop_drop, show hl_u.val + 8 = hl8.val by omega, hout1_drop_hl8]
      obtain ⟨⟨r_w, s3⟩, hiw, hwrite_ok⟩ := ok_of_spec
        (IcmpWrite.write_ok_cases { checksum := 0#u16, message := .V4EchoReply request } s2)
      have hr_w_ok : ∃ nw : Usize, r_w = .Ok nw ∧ nw.val = 8 ∧ s3.length = s2.length := by
        cases r_w with
        | Ok nw =>
          obtain ⟨_, _, _, _, _, _, _, hnf, _, hs3l, _⟩ := hwrite_ok
          refine ⟨nw, rfl, ?_, hs3l⟩
          simp [IcmpWrite.fieldsOf, Wire.beBytes] at hnf; exact hnf
        | Err err =>
          exfalso
          obtain ⟨o', ho'⟩ := v4_icmp_write_ok (.V4EchoReply request) s2 (by omega) trivial
          rw [ho'] at hiw
          have heq : (core.result.Result.Ok 8#usize, o') = (core.result.Result.Err err, s3) := by
            simpa only [Result.ok.injEq] using hiw
          exact absurd (Prod.mk.inj heq).1 (fun h => by cases h)
      obtain ⟨nw, rfl, hnw8, hs3_len⟩ := hr_w_ok
      obtain ⟨⟨ok_s, s6⟩, hseal, _, _, _⟩ := ok_of_spec (IcmpChecksum.icmp4_seal s3)
      have hws := IcmpWrite.icmp4_write_seal { checksum := 0#u16, message := .V4EchoReply request } s2 trivial
      rw [hiw, bind_ok] at hws
      change (do let (ok', o') ← fictionet_proto_ip.icmp.seal4 s3; ok (core.result.Result.Ok (nw, ok'), o')) ⦃ _ ⦄ at hws
      rw [hseal, bind_ok] at hws
      change ok (core.result.Result.Ok (nw, ok_s), s6) ⦃ _ ⦄ at hws
      rw [WP.spec_ok] at hws
      obtain ⟨_, hlen6, _, henc_i⟩ := hws
      -- Match `s3` with `s5 = out2[hl_u..]`:
      let out2 := back2 s3
      have hout2_len : out2.length = totU.val := by
        show out2.val.length = totU.val; rw [hback2, List.length_setSlice!]; exact hout1_len
      obtain ⟨⟨s5, back3⟩, hmut3, hs5_v, _, hback3⟩ := ok_of_spec (show
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out2
            { start := hl_u } ⦃ r =>
            r.1.val = out2.val.drop hl_u.val ∧ r.1.length = out2.length - hl_u.val ∧
            ∀ s', (r.2 s').val = out2.val.setSlice! hl_u.val s'.val ⦄ by
        step as ⟨s', hs', hsl', hbk⟩; exact ⟨hs', hsl', fun t => hbk t⟩)
      have hs5_is_s3 : s5 = s3 := by
        apply Slice.ext s5 s3
        rw [hs5_v, hback2]
        have h1 : s3.val.length = totU.val - hl_u.val := by show s3.length = _; rw [hs3_len, hs2_len_eq]; omega
        have h2 : out1.val.length = totU.val := hout1_len
        rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
      have hseal_s5 : fictionet_proto_ip.icmp.seal4 s5 = ok (ok_s, s6) := by
        rw [hs5_is_s3]; exact hseal
      -- Now step through the IPv4 header + route option writes on `out3 = back3 s6`!
      let out3 := back3 s6
      have hout3_len : out3.length = totU.val := by
        show out3.val.length = totU.val; rw [hback3, List.length_setSlice!]; exact hout2_len
      have hout3_drop_hl : out3.val.drop hl_u.val = s6.val := by
        rw [hback3]
        have h1 : s6.val.length = totU.val - hl_u.val := by
          show s6.length = _; rw [hlen6, hs3_len, hs2_len_eq, htot_eq, hhl_eq]; omega
        have h2 : out2.val.length = totU.val := hout2_len
        rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨ihl_us, hihl_us, hihl_usv⟩ := ok_of_spec (Usize.div_spec (x := hl_u) (y := 4#usize) (by decide))
      let ihl8 : U8 := UScalar.cast .U8 ihl_us
      have hihl8v : ihl8.val = hdr_len / 4 := by
        rw [UScalar.cast_val_eq, hihl_usv, hhl_eq]; exact Nat.mod_eq_of_lt (by dsimp only [hdr_len]; omega)
      let z0 : U8 := 64#u8 ||| ihl8
      have hz0v : z0.val = 64 + hdr_len / 4 := by
        have := Ipv4Decode.lor_eq_add 64 ihl8.val 4 (by decide) (by rw [hihl8v]; dsimp only [hdr_len]; omega)
        simpa [z0, UScalar.val_or, hihl8v] using this
      -- Step `out3` through `out17` (all header bytes before checksum):
      have hwr_step : ∀ (sl : Slice U8) (a b : Usize) (bs : Slice U8)
          (h1 : a.val ≤ b.val) (h2 : b.val ≤ sl.length) (h3 : bs.length = b.val - a.val),
          ∃ sl', (do
            let (s, bk) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) sl
              { start := a, «end» := b }
            let s' ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s bs
            ok (bk s')) = ok sl' ∧
            sl'.val = sl.val.setSlice! a.val bs.val ∧ sl'.length = sl.length := by
        intro sl a b bs h1 h2 h3
        obtain ⟨⟨s, bk⟩, hm, _, hsl, hbk⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) sl
              { start := a, «end» := b } ⦃ r =>
              r.1.val = sl.val.slice a.val b.val ∧ r.1.length = b.val - a.val ∧
              ∀ t, (r.2 t).val = sl.val.setSlice! a.val t.val ⦄ by
          step as ⟨s, hs, hsl, hbk⟩; exact ⟨hs, hsl, fun t => by rw [hbk t, Slice.setSlice!_val]⟩)
        have hlen_eq : s.length = bs.length := by omega
        obtain ⟨s', hc, hcv⟩ := ok_of_spec (show
            core.slice.Slice.copy_from_slice core.marker.CopyU8 s bs ⦃ r => r.val = bs.val ⦄ by
          step as ⟨r, hr⟩; exact congrArg Slice.val hr)
        exact ⟨bk s', by simp [hm, hc], by rw [hbk, hcv], by show (bk s').val.length = sl.val.length; rw [hbk, List.length_setSlice!]⟩
      -- Helper for writing fixed header + options into `out3` and proving `out17.val = hdrList ... 0 0 ... O ++ s6.val`:
      have htot_ge28 : 28 ≤ totU.val := by rw [htot_eq]; dsimp only [hdr_len]; omega
      have hlen_u16 : ∀ x : U16, (Array.to_slice (core.num.U16.to_be_bytes x)).length = 2 :=
        fun x => by simp [Slice.length, Array.to_slice]
      have hlen_u32 : ∀ x : U32, (Array.to_slice (core.num.U32.to_be_bytes x)).length = 4 :=
        fun x => by simp [Slice.length, Array.to_slice]
      obtain ⟨out4, hout4, hout4v⟩ := ok_of_spec (Slice.update_spec out3 0#usize z0 (by omega))
      have hlen4 : out4.length = totU.val := by show out4.val.length = _; rw [hout4v, List.length_set]; exact hout3_len
      obtain ⟨out5, hout5, hout5v⟩ := ok_of_spec (Slice.update_spec out4 1#usize 0#u8 (by omega))
      let tot16 : U16 := UScalar.cast .U16 totU
      have htot16v : tot16.val = totU.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hlen5 : out5.length = totU.val := by
        show out5.val.length = totU.val; rw [hout5v, List.length_set]; exact hlen4
      obtain ⟨out6, hout6, hout6v, hlen6'⟩ := hwr_step out5 2#usize 4#usize (Array.to_slice (core.num.U16.to_be_bytes tot16)) (by decide) (by omega) (hlen_u16 tot16)
      obtain ⟨out7, hout7, hout7v, hlen7'⟩ := hwr_step out6 4#usize 6#usize (Array.to_slice (core.num.U16.to_be_bytes 0#u16)) (by decide) (by omega) (hlen_u16 0#u16)
      obtain ⟨out8, hout8, hout8v, hlen8'⟩ := hwr_step out7 6#usize 8#usize (Array.to_slice (core.num.U16.to_be_bytes 16384#u16)) (by decide) (by omega) (hlen_u16 16384#u16)
      obtain ⟨out9, hout9, hout9v⟩ := ok_of_spec (Slice.update_spec out8 8#usize s.host.config.hop_limit (by omega))
      have hlen9' : out9.length = totU.val := by show out9.val.length = _; rw [hout9v, List.length_set]; exact hlen8'.trans (hlen7'.trans (hlen6'.trans hlen5))
      obtain ⟨out10, hout10, hout10v⟩ := ok_of_spec (Slice.update_spec out9 9#usize v4.ICMP (by omega))
      have hlen10' : out10.length = totU.val := by show out10.val.length = _; rw [hout10v, List.length_set]; exact hlen9'
      obtain ⟨out11, hout11, hout11v, hlen11'⟩ := hwr_step out10 10#usize 12#usize (Array.to_slice (core.num.U16.to_be_bytes 0#u16)) (by decide) (by omega) (hlen_u16 0#u16)
      obtain ⟨out12, hout12, hout12v, hlen12'⟩ := hwr_step out11 12#usize 16#usize (Array.to_slice (core.num.U32.to_be_bytes from_)) (by decide) (by omega) (hlen_u32 from_)
      obtain ⟨out13, hout13, hout13v, hlen13'⟩ := hwr_step out12 16#usize 20#usize (Array.to_slice (core.num.U32.to_be_bytes route.dst)) (by decide) (by omega) (hlen_u32 route.dst)
      have hlen13 : out13.length = totU.val := hlen13'.trans (hlen12'.trans (hlen11'.trans hlen10'))
      obtain ⟨out14, hout14, hout14v⟩ := ok_of_spec (Slice.update_spec out13 20#usize route.opt_kind (by omega))
      have hlen14 : out14.length = totU.val := by show out14.val.length = _; rw [hout14v, List.length_set]; exact hlen13
      obtain ⟨i11, hi11, hi11v⟩ := ok_of_spec (Usize.add_spec (x := 3#usize) (y := i_c4) (by scalar_tac))
      let opt_len8 : U8 := UScalar.cast .U8 i11
      have hopt_len8_eq : opt_len8 = UScalar.ofNat (3 + (route.hops.val.take route.count.val).length * 4) (by simp; omega) := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, hi11v, hi_c4v]; simp [UScalar.ofNat, Nat.min_eq_left hcnt_le9]
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨out15, hout15, hout15v⟩ := ok_of_spec (Slice.update_spec out14 21#usize opt_len8 (by omega))
      have hlen15 : out15.length = totU.val := by show out15.val.length = _; rw [hout15v, List.length_set]; exact hlen14
      obtain ⟨s25, hs25, hs25v⟩ := ok_of_spec (Slice.update_spec out15 22#usize 4#u8 (by omega))
      have hlen25 : s25.length = totU.val := by show s25.val.length = _; rw [hs25v, List.length_set]; exact hlen15
      obtain ⟨out16, hout16, hlen16, htk16, hdr16, hsl16⟩ := ok_of_spec
        (send_echo_with_route_loop_spec route.hops route.count hcnt_le9 route.count.val 0#usize s25 (by simp) (by omega))
      obtain ⟨i13, hi13, hi13v⟩ := ok_of_spec (Usize.mul_spec (x := route.count) (y := 4#usize) (by scalar_tac))
      obtain ⟨i14, hi14, hi14v⟩ := ok_of_spec (Usize.add_spec (x := 23#usize) (y := i13) (by scalar_tac))
      obtain ⟨out17, hout17, hout17v⟩ := ok_of_spec (Slice.update_spec out16 i14 0#u8 (by omega))
      have hlen17 : out17.length = totU.val := by show out17.val.length = _; rw [hout17v, List.length_set]; exact hlen16.trans hlen25
      let hops_l : List U32 := route.hops.val.take route.count.val
      have hhops_len : hops_l.length = route.count.val := by simp [hops_l, hcnt_le9]
      let O : List U8 := [route.opt_kind, UScalar.ofNat (3 + hops_l.length * 4) (by omega), 4#u8] ++ routeHopsBytes hops_l ++ [0#u8]
      have hOlen : O.length = 4 + route.count.val * 4 := by simp [O, routeHopsBytes_len, hhops_len]; omega
      let z2 : U8 := Wire.byte (totU.val / 256)
      let z3 : U8 := Wire.byte totU.val
      have htot_be : (core.num.U16.to_be_bytes tot16).val = [z2, z3] := by
        rw [Ipv4Write.u16_to_be_bytes, Ipv4Write.be2_eq, htot16v]
      have h0_be : (core.num.U16.to_be_bytes 0#u16).val = [0#u8, 0#u8] := by decide
      have hdf_be : (core.num.U16.to_be_bytes 16384#u16).val = [64#u8, 0#u8] := by decide
      let H0 : List U8 := Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 c.hop_limit 1#u8 0#u8 0#u8
        (core.num.U32.to_be_bytes from_).val (core.num.U32.to_be_bytes route.dst).val O
      have hH0_len : H0.length = hdr_len := by
        simp [H0, Ipv4Encode.hdrList, hOlen, hdr_len]; omega
      -- Show `out17.val = H0 ++ s6.val`:
      have hout17_eq : out17.val = H0 ++ s6.val := by
        -- Compare byte-by-byte across `[0..23)`, `[23..23+4*cnt)`, `23+4*cnt`, and `[hdr_len..totU)`:
        have hlen_rhs : (H0 ++ s6.val).length = totU.val := by
          rw [List.length_append, hH0_len]; show hdr_len + s6.length = totU.val; rw [hlen6, hs2_len_eq]; omega
        -- Collapse the 23-byte prefix of `s25` using `Ipv4Write.wr_wr'` / `set_wr'`:
        have hs25_tk23 : s25.val.take 23 =
            [z0, 0#u8, z2, z3, 0#u8, 0#u8, 64#u8, 0#u8, c.hop_limit, 1#u8, 0#u8, 0#u8] ++
            (core.num.U32.to_be_bytes from_).val ++ (core.num.U32.to_be_bytes route.dst).val ++
            [route.opt_kind, opt_len8, 4#u8] := by
          have hset : ∀ (l : List U8) (a : Nat) (x : U8), a < l.length → l.set a x = Ipv4Write.wr l a [x] := Ipv4Write.set_wr
          have hss : ∀ (l w : List U8) (a : Nat), a + w.length ≤ l.length → l.setSlice! a w = Ipv4Write.wr l a w := Ipv4Write.setSlice_wr
          rw [hs25v, hout15v, hout14v, hout13v, hout12v, hout11v, hout10v, hout9v, hout8v, hout7v, hout6v, hout5v, hout4v]
          rw [htot_be, h0_be, hdf_be, hinv.cfgEq, hicmp_n]
          simp only [show out3.val.length = totU.val from hout3_len]
          repeat (first
            | rw [Ipv4Write.set_wr _ _ _ (by simp [List.length_set, List.length_setSlice!]; omega)]
            | rw [Ipv4Write.setSlice_wr _ _ _ (by simp [List.length_set, List.length_setSlice!]; omega)])
          repeat rw [Ipv4Write.wr_wr' _ _ _ _ _ (by simp) (by simp; omega)]
          rw [Ipv4Write.wr_zero]
          have hpre_len : ([z0, 0#u8, z2, z3, 0#u8, 0#u8, 64#u8, 0#u8, c.hop_limit, 1#u8, 0#u8, 0#u8] ++
              (core.num.U32.to_be_bytes from_).val ++ (core.num.U32.to_be_bytes route.dst).val ++
              [route.opt_kind, opt_len8, 4#u8]).length = 23 := by simp
          simp only [List.cons_append, List.nil_append, List.append_assoc] at hpre_len ⊢
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hs25_drop_hl : s25.val.drop hdr_len = s6.val := by
          rw [← hout3_drop_hl, ← hhl_eq]
          rw [hs25v, hout15v, hout14v, hout13v, hout12v, hout11v, hout10v, hout9v, hout8v, hout7v, hout6v, hout5v, hout4v]
          apply List.ext_getElem
          · simp [List.length_set, List.length_setSlice!]
          · intro j hj1 hj2
            rw [List.getElem_drop, List.getElem_drop]
            have hge23 : 23 ≤ hl_u.val + j := by omega
            have hlen_all : out3.val.length = totU.val := hout3_len
            have hget_eq : (out3.val.set 0 z0 |>.set 1 0#u8
                |>.setSlice! 2 (core.num.U16.to_be_bytes tot16).val
                |>.setSlice! 4 (core.num.U16.to_be_bytes 0#u16).val
                |>.setSlice! 6 (core.num.U16.to_be_bytes 16384#u16).val
                |>.set 8 s.host.config.hop_limit |>.set 9 v4.ICMP
                |>.setSlice! 10 (core.num.U16.to_be_bytes 0#u16).val
                |>.setSlice! 12 (core.num.U32.to_be_bytes from_).val
                |>.setSlice! 16 (core.num.U32.to_be_bytes route.dst).val
                |>.set 20 route.opt_kind |>.set 21 opt_len8 |>.set 22 4#u8)[hl_u.val + j]? =
                out3.val[hl_u.val + j]? := by
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              rw [List.setSlice!_getElem?_same _ _ _ _ (Or.inr (by simp; omega))]
              rw [List.setSlice!_getElem?_same _ _ _ _ (Or.inr (by simp; omega))]
              rw [List.setSlice!_getElem?_same _ _ _ _ (Or.inr (by simp; omega))]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
              rw [List.setSlice!_getElem?_same _ _ _ _ (Or.inr (by simp; omega))]
              rw [List.setSlice!_getElem?_same _ _ _ _ (Or.inr (by simp; omega))]
              rw [List.setSlice!_getElem?_same _ _ _ _ (Or.inr (by simp; omega))]
              rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
            rw [List.getElem?_eq_getElem (by simp at hj1; omega), List.getElem?_eq_getElem (by simp at hj2; omega)] at hget_eq
            exact Option.some.inj hget_eq
        -- Now glue `[0..23)`, `[23..23+4*cnt)`, `[23+4*cnt]` (= `0#u8`), `[hdr_len..totU)`:
        have h16_tk : out16.val.take (23 + route.count.val * 4) =
            [z0, 0#u8, z2, z3, 0#u8, 0#u8, 64#u8, 0#u8, c.hop_limit, 1#u8, 0#u8, 0#u8] ++
            (core.num.U32.to_be_bytes from_).val ++ (core.num.U32.to_be_bytes route.dst).val ++
            [route.opt_kind, opt_len8, 4#u8] ++ routeHopsBytes hops_l := by
          have hsp : out16.val.take (23 + route.count.val * 4) =
              out16.val.take 23 ++ out16.val.slice 23 (23 + route.count.val * 4) := by
            unfold List.slice
            have : out16.val.take (23 + route.count.val * 4) =
                (out16.val.take (23 + route.count.val * 4)).take 23 ++
                (out16.val.take (23 + route.count.val * 4)).drop 23 := (List.take_append_drop _ _).symm
            rw [this, List.take_take, Nat.min_eq_left (by omega), List.drop_take]
          rw [hsp, show out16.val.take 23 = s25.val.take 23 from by simpa using htk16, hs25_tk23]
          simpa [hops_l] using hsl16
        have h16_dr : out16.val.drop hdr_len = s6.val := by
          have h1 : hdr_len = (23 + route.count.val * 4) + 1 := by dsimp only [hdr_len]; omega
          rw [h1, ← List.drop_drop, hdr16, List.drop_drop, ← h1, hs25_drop_hl]
        have hi14_eq : i14.val = 23 + route.count.val * 4 := by rw [hi14v, hi13v]
        have h17_eq : out17.val = out16.val.take (23 + route.count.val * 4) ++ [0#u8] ++ out16.val.drop hdr_len := by
          rw [hout17v, hi14_eq]
          have hlt16 : 23 + route.count.val * 4 < out16.val.length := by
            show _ < out16.length; rw [hlen16, hlen25, htot_eq]; dsimp only [hdr_len]; omega
          rw [List.set_eq_take_cons_drop _ _ hlt16]
          simp [show 23 + route.count.val * 4 + 1 = hdr_len by dsimp only [hdr_len]; omega]
        rw [h17_eq, h16_tk, h16_dr]
        simp [H0, Ipv4Encode.hdrList, O, hopt_len8_eq, List.append_assoc]
      -- Compute header checksum `csum`:
      obtain ⟨s26, hs26, hs26v, _⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) out17
            { «end» := hl_u } ⦃ sl => sl.val = out17.val.slice 0 hl_u.val ∧ sl.length = hl_u.val ⦄ by
        step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
      have hs26_eq : s26.val = H0 := by
        rw [hs26v, hout17_eq, List.slice, List.drop_zero, Nat.sub_zero, hhl_eq, ← hH0_len, List.take_left]
      obtain ⟨csum, hcsum, hcsum_v⟩ := ok_of_spec (ChecksumSpec.internet_spec s26)
      rw [hs26_eq] at hcsum_v
      obtain ⟨out18, hout18, hout18v, hlen18⟩ := hwr_step out17 10#usize 12#usize
        (Array.to_slice (core.num.U16.to_be_bytes csum)) (by decide) (by omega) (hlen_u16 csum)
      let c0 : U8 := Wire.byte (csum.val / 256)
      let c1 : U8 := Wire.byte csum.val
      have hcsum_be : (core.num.U16.to_be_bytes csum).val = [c0, c1] := by
        rw [Ipv4Write.u16_to_be_bytes, Ipv4Write.be2_eq]
      let H1 : List U8 := Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 c.hop_limit 1#u8 c0 c1
        (core.num.U32.to_be_bytes from_).val (core.num.U32.to_be_bytes route.dst).val O
      have hout18_eq : out18.val = H1 ++ s6.val := by
        rw [hout18v, hout17_eq, hcsum_be]
        rw [Ipv4Write.setSlice_wr _ _ _ (by simp [hH0_len]; dsimp only [hdr_len]; omega)]
        simp only [H0, H1, Ipv4Encode.hdrList, List.cons_append, List.nil_append, Ipv4Write.wr]
        rfl
      -- Apply `routeOpts_frame_and_encodes`:
      obtain ⟨dg, henc4, hmean_f, hihl4, htl4, htos4, _, hdf4, hmf4, hfo4, httl4, hpr4, hsrc4, hdst4, hpay4, hopt_mem⟩ :=
        routeOpts_frame_and_encodes route.opt_kind hk_sr hops_l (by rw [hhops_len]; exact hcnt_pos)
          (by rw [hhops_len]; exact hcnt_le9) z0 z2 z3 c.hop_limit c0 c1
          (core.num.U32.to_be_bytes from_).val (core.num.U32.to_be_bytes route.dst).val s6.val
          (by simp) (by simp) O rfl (by rw [hOlen]; exact hz0v)
          (by simp only [z2, z3, Wire.byte_val, hOlen]; show totU.val / 256 % 256 * 256 + totU.val % 256 = 20 + (4 + route.count.val * 4) + s6.length
              rw [hlen6, hs2_len_eq, htot_eq]; dsimp only [hdr_len]; omega)
          (by simp only [c0, c1, Wire.byte_val]; have := u16_lt csum; rw [← hcsum_v]; omega)
      have hwire18 : wire out18.val = wire H1 ++ wire s6.val := by rw [hout18_eq, wire_append]
      rw [← hwire18] at henc4 hmean_f
      -- Push onto `host.icmp`:
      let place1 := back0 out18
      have hplace1_len : place1.length = s.host.icmp.size.val := by
        show place1.val.length = _; rw [hback0, List.length_setSlice!]; exact hplen
      have hplace1_take : place1.val.take totU.val = out18.val := by
        rw [hback0]
        have hl18 : out18.val.length = totU.val := hlen18.trans hlen17
        unfold List.setSlice!
        have hle_p : totU.val ≤ place.val.length := by show totU.val ≤ place.length; omega
        simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl18, Nat.min_eq_left hle_p]
        rw [List.take_append_of_le_length (by simp [hl18]), List.take_take, Nat.min_self,
          List.take_of_length_le (by rw [hl18])]
      obtain ⟨_, _, _, _, _, hpush_fn⟩ := hback_all place1 hplace1_len
      obtain ⟨icmp', hpush, howes', hcnt_eq', hsz_eq'⟩ := hpush_fn totU
        (.V4 (core.num.U32.to_be_bytes nh)) (by omega)
      let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, wire out18.val, 0⟩
      have hf_eq : (⟨addrOf (.V4 (core.num.U32.to_be_bytes nh)), wire (place1.val.take totU.val), 0⟩ : StackBoundary.Frame) = f := by
        simp [f, addrOf, u32_to_be_bytes_wire, hplace1_take]
      rw [hf_eq] at howes'
      have hf_len : f.bytes.length = totU.val := by dsimp only [f]; rw [wire_length]; exact hlen18.trans hlen17
      have hbe_from : beNat (wire (core.num.U32.to_be_bytes from_).val) 0 4 = from_.val := by
        rw [u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt from_)
      have hbe_dst : beNat (wire (core.num.U32.to_be_bytes route.dst).val) 0 4 = route.dst.val := by
        rw [u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt route.dst)
      have hnot6 : ¬ (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) := by
        rintro ⟨_, h6⟩
        have hb0 : byteAt f.bytes 0 = z0.val := by dsimp only [f]; rw [hout18_eq]; simp [H1, Ipv4Encode.hdrList, byteAt, wire]
        rw [hb0, hz0v] at h6; dsimp only [hdr_len] at h6; omega
      have hkey4_f : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 route.dst.val, 0⟩ := by
        have hlen_ge20 : 20 ≤ f.bytes.length := by omega
        have hsrc_f : source4 f.bytes = natBytes 4 from_.val := by
          dsimp only [f]; rw [hout18_eq]; unfold source4 slice
          simp only [H1, Ipv4Encode.hdrList, List.cons_append, List.nil_append, wire, List.map_append, List.map_cons]
          rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
              List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
              List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
          have h4 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (core.num.U32.to_be_bytes from_).val).length = 4 := by simp
          rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          exact u32_to_be_bytes_wire from_
        have hdst_f : destination4 f.bytes = natBytes 4 route.dst.val := by
          dsimp only [f]; rw [hout18_eq]; unfold destination4 slice
          simp only [H1, Ipv4Encode.hdrList, List.cons_append, List.nil_append, wire, List.map_append, List.map_cons]
          rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
              List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
              List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
          have h4 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (core.num.U32.to_be_bytes from_).val).length = 4 := by simp
          have h4' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (core.num.U32.to_be_bytes route.dst).val).length = 4 := by simp
          rw [List.append_assoc, List.drop_append_of_le_length (by omega), show (4 : Nat) - 4 = 0 from rfl, List.drop_zero]
          rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          exact u32_to_be_bytes_wire route.dst
        have htos_f : v4Tos f.bytes = 0 := by
          dsimp only [f]; rw [hout18_eq]; simp [H1, Ipv4Encode.hdrList, v4Tos, byteAt, wire]
        simp [Whole.key4, hsrc_f, hdst_f, htos_f]
      have howed_f : OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f := by
        unfold OwedFrameOk
        have hdec : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := decide_eq_false hnot6
        refine ⟨by rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte]; omega, rfl,
          fun _ => ⟨dg, hmean_f, hdf4, hmf4, hfo4⟩, fun st hst => ?_⟩
        rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte, hkey4_f]
        have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) st hst from_ route.dst 0#u8
        rw [hhop_case] at hfh; exact hfh
      let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with icmp := icmp' }
      have hinv' : IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f)) :=
        { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
          pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
          groups4 := hinv.groups4, groups6 := hinv.groups6,
          last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
          reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
          owed := by simpa [State.owe, h'] using howes',
          icmpCountHalf := by simpa [h', hcnt_eq'] using hinv.icmpCountHalf,
          icmpSize := by simpa [h', hsz_eq'] using hinv.icmpSize,
          owedOk := by
            intro fr hfr
            simp only [State.owe, Option.toList_some, List.mem_append, List.mem_singleton] at hfr
            rcases hfr with hm | rfl
            · exact hinv.owedOk fr hm
            · exact howed_f
          limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow, paths := hinv.paths,
          sent4Atomic := hinv.sent4Atomic, noIpsec := hinv.noIpsec, defaults := hinv.defaults }
      have hx_enc : Icmp4Encodes (.echoReply 0 request.identifier.bv request.sequence.bv (wire pay.val)) dg.payload := by
        rw [hpay4]
        have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
          BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
        have hd8 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire pay.val := by
          rw [← List.map_drop, hs2_drop8]; rfl
        simpa [wire, hd8, hbv16] using henc_i
      have hrun_eq : v4.send_echo_with_route mem s.host from_ route request data = ok h' := by
        unfold v4.send_echo_with_route
        rcases hpm : s.host.payload_max with ⟨p4, p6⟩
        rw [hpm] at hmtu_cap
        simp only [hi_c4, hopt_len, hhl_u, hohop, lift, bind_ok, hmtu_cap, hcap_op, hhl8,
          hnot_lt_hl8, ↓reduceIte, hi4, hroomU, hpay_op, htotU, hslot_op, hnot_gt_pl,
          hmut0, hmut1, hcopy1, hmut2, hiw, hmut3, hseal_s5, hihl_us,
          hout4, hout5, hout6, hout7, hout8, hout9, hout10, hout11, hout12, hout13,
          hout14, hi11, hout15, hs25, hout16, hi13, hi14, hout17, hs26, hcsum, hout18, hpush,
          out1, out2, out3, place1, h', tot16, ihl8, z0, opt_len8]
      refine ⟨h', hrun_eq, rfl, rfl, Or.inr (Or.inr ⟨nh, f, dg, wire pay.val, hhop_case,
        by omega, rfl, ⟨henc4, by rw [htos4]; rfl⟩, ⟨hfo4, hmf4⟩, by rw [hihl4, hOlen],
        htos4, by rw [htl4, hOlen, wire_length]; show 20 + (4 + route.count.val * 4) + s6.length = _; rw [hlen6, hs2_len_eq]; dsimp only [hdr_len]; omega,
        httl4, hpr4, BitVec.eq_of_toNat_eq (by rw [hsrc4, hbe_from]; rfl),
        BitVec.eq_of_toNat_eq (by rw [hdst4, hbe_dst]; rfl),
        hx_enc, hpay_rel, hopt_mem, howed_f, hinv'⟩)⟩

/-- Unconditional IPv4 ICMP Echo Request handler (`v4.echo`), covering both direct
and source-routed Echo Replies, forbidden reply targets, and no-route cases. -/
private theorem v4_echo_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (h : fictionet_proto_ip.ipv4.Header) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (w : List UInt8) (hw_eq : w = wire p.val)
    (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast) (hnl_b : link ≠ .broadcast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link)
    (hloc_d : IsLocal4 e4 h.destination)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (h8 : 8 ≤ (payload4 w).length) (hcv : ChecksumVerifies (payload4 w))
    (ht8 : byteAt (payload4 w) 0 = 8) (hc0 : byteAt (payload4 w) 1 = 0)
    (hmean_echo : icmp4Meaning (payload4 w) = some (.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8)))
    (t : Nat) :
    ∃ h', v4.echo mem s.host h req p = ok h' ∧
      h'.limit.last = s.host.limit.last ∧ h'.now = s.host.now ∧
      ((0 < s.host.icmp.len.val ∧ IpInv mem c e4 e6 g4 g6 { s with host := h' } q) ∨
       (∃ act owe,
          Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act owe q.paths ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe })) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hmtu := hostOf_mtu4_ge_576 hinv.cfgOk
  have hicmp_sz := hinv.icmpSize
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
    specDest_choice c e4 e6 g4 g6 hinv.cfgOk w hw.1 link haddr d_m hdm
  have hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) w link :=
    ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => ⟨hcv, h8, Or.inr (Or.inr (Or.inl ht8))⟩⟩
  have hno_err : ∀ e, ¬ Icmp4HasError d_m.payload e := by
    intro e he; rw [hdm_pay] at he
    cases e with
    | truncated =>
      unfold Icmp4HasError icmpType at he; rw [ht8] at he
      rw [show icmp4MinLength 8 = 8 by decide] at he
      omega
    | badChecksum => exact he.2 hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [ht8] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes at he; rw [ht8, hc0] at he; simp at he
    | shortQuote => unfold Icmp4HasError icmpType at he; rw [ht8] at he; simp at he
  have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
    have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; have := hw.1; omega
    rw [← natBytes_addr4 _ h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
      rw [hdst]; unfold destination4 v4Dst be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
  have hsrc_dm : d_m.header.src = h.source.bv := by
    unfold ipv4Meaning at hdm; dsimp only at hdm
    split at hdm
    · split at hdm
      · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)])
      · cases hdm
    · cases hdm
  obtain ⟨hnb_d, hlt14_d, hne0_d, hne127_d⟩ := local4_facts c e4 e6 g4 g6 hinv.cfgOk h.destination hloc_d
  have hspec_eq : spec_c = some (destination4 w) := by
    have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, broadcastTo4_hostOf_iff]; exact hnb_d)
    have hmf_d : multicast4 (destination4 w) = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, multicast4_natBytes]; omega)
    unfold SpecDest at hspec_c
    simp only [Bool.false_eq_true, ↓reduceIte, hbf, hmf_d, Bool.or_self] at hspec_c
    exact hspec_c
  have hspec_bv : addr4 (spec_c.getD []) = h.destination.bv := by
    rw [hspec_eq]; simp only [Option.getD_some]; rw [hdst_nb, addr4_natBytes h.destination]
  -- Helper: build `Answer4 ... .discard []` from a discard reason:
  have hdisc_ans : (v4IsThisNetwork d_m.header.src ∨ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) (v4ReplyTarget d_m)) →
      ∃ act owe, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act owe q.paths ∧
        IpInv mem c e4 e6 g4 g6 { s with host := s.host } { q with owed := q.owed ++ owe } := by
    intro hwhy
    refine ⟨.discard, [], ⟨fun _ => ⟨d_m, hdm, fun _ =>
      ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
        by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
        ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo, Or.inr ⟨rfl, Or.inr hwhy⟩⟩, rfl, rfl⟩,
      fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩,
      by have : { q with owed := q.owed ++ [] } = q := by cases q; simp
         rw [this]; exact hinv⟩
  -- Helper: given a target `tgt : U32` not forbidden, build `Ipv4HostMaySend` + `¬ directedBroadcast`:
  have hmay_send_of : ∀ (tgt : U32) (out : Ipv4Datagram),
      ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) tgt.bv →
      out.header.ttl.toNat = c.hop_limit.val →
      out.header.src = h.destination.bv → out.header.dst = tgt.bv →
      Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out ∧
      ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast out.header.dst ∧
      ¬ v4IsThisNetwork out.header.dst ∧ ¬ v4IsLoopback out.header.dst ∧
      ¬ v4IsLimitedBroadcast out.header.dst ∧ ¬ v4IsMulticast out.header.dst ∧ ¬ v4IsClassE out.header.dst := by
    intro tgt out hnf httl_o hsrc_o hdst_o
    unfold v4ReplyTargetForbidden at hnf; push Not at hnf
    obtain ⟨h0t, h127t, hlimt, hdirt, hmct, hcet⟩ := hnf
    refine ⟨⟨by rw [httl_o]; have := hinv.cfgOk.2.2.1; omega,
      Or.inl ⟨by rw [hsrc_o]; show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 h.destination.val) = true
                 rw [local4_hostOf_iff]; exact hloc_d,
        by unfold v4IsThisNetwork; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 0; omega,
        by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_d (Or.inl (by simpa using e)),
        by rw [hsrc_o]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h.destination.val) = true
           rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1)),
        by unfold v4IsMulticast; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 28 = 14; omega⟩,
      by rw [hdst_o]; exact h0t,
      fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 127; omega,
        by rw [hdst_o]; exact h127t⟩,
      fun hc => by cases hc⟩,
      by rw [hdst_o]; exact hdirt,
      by rw [hdst_o]; exact h0t, by rw [hdst_o]; exact h127t,
      by rw [hdst_o]; exact hlimt, by rw [hdst_o]; exact hmct, by rw [hdst_o]; exact hcet⟩
  obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
    step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  by_cases hs0 : s24 = 0#u32
  · refine ⟨s.host, by unfold v4.echo; simp [hs24, hs0], rfl, rfl, Or.inr ?_⟩
    apply hdisc_ans; left
    unfold v4IsThisNetwork; rw [hsrc_dm]
    have : h.source.val / 2 ^ 24 = 0 := by rw [← hs24v, hs0]; rfl
    exact this
  have hsnz : h.source.val / 2 ^ 24 ≠ 0 := fun e => hs0 (UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl))
  have hnsrc0 : ¬ v4IsThisNetwork d_m.header.src := by
    unfold v4IsThisNetwork; rw [hsrc_dm]; exact hsnz
  -- Slice `data = p[h.header_len + 8 .. h.total_len]`:
  have hhl_tl := hw.2.2.2.1
  have htl_le := hw.2.2.2.2.1
  have hhl60 : h.header_len.val ≤ 60 := by
    rw [hhl]; unfold v4HeaderLen; have : v4Ihl w < 16 := by unfold v4Ihl; omega
    omega
  have hpay_len : (payload4 w).length = v4TotalLength w - v4HeaderLen w := by
    unfold payload4 slice; simp only [List.length_take, List.length_drop]; unfold v4HeaderLen at hhl_tl ⊢; omega
  have hhl8_le : h.header_len.val + 8 ≤ h.total_len.val := by omega
  have hpl_ge : h.total_len.val ≤ p.length := by
    have hp_len : p.length = w.length := by rw [hw_eq, wire_length]
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := h.header_len) (y := 8#usize) (by scalar_tac))
  obtain ⟨data, hdata, hdata_eq, hdata_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := i1, «end» := h.total_len } ⦃ sl =>
        sl.val = p.val.slice i1.val h.total_len.val ∧ sl.length = h.total_len.val - i1.val ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hdata_w : wire data.val = (payload4 w).drop 8 := by
    rw [hdata_eq, hi1v, hw_eq, hhl, htl]; unfold payload4 slice v4HeaderLen
    unfold v4HeaderLen at hhl_tl hhl
    simp only [List.slice, wire_take, wire_drop, List.drop_drop, List.drop_take]
    rw [← hw_eq]; congr 1
  have hdl_eq : ((payload4 w).drop 8).length = data.length := by rw [← hdata_w, wire_length]
  -- Helper for the direct reply path (used both when `header_len = 20` and when `reverse_source_route = none`):
  have hdirect_path :
      v4ReplyTarget d_m = h.source.bv →
      (∀ out : Ipv4Datagram, out.header.dst = h.source.bv → ReturnRouteRule d_m out) →
      ∃ h', (do
        let b ← v4.reply_target_forbidden mem s.host h.source
        if b then ok s.host
        else
          let slot ← lift (core.num.Usize.saturating_sub s.host.icmp.size v4.HEADER)
          let (i2, _) := s.host.payload_max
          let max ← lift (UScalar.cast .Usize i2)
          let most ← if max < slot then ok max else ok slot
          let room ← lift (core.num.Usize.saturating_sub most 8#usize)
          let data1 ← if Slice.len data > room then
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := room }
            else ok data
          v4.send mem s.host (h.destination, h.source) (.V4EchoReply req) data1) = ok h' ∧
      h'.limit.last = s.host.limit.last ∧ h'.now = s.host.now ∧
      ((0 < s.host.icmp.len.val ∧ IpInv mem c e4 e6 g4 g6 { s with host := h' } q) ∨
       (∃ act owe,
          Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act owe q.paths ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe })) := by
    intro hrt_src hrrr_src
    obtain ⟨bforb, hbforb, hbforb_iff⟩ := ok_of_spec
      (reply_target_forbidden_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq h.source)
    cases bforb with
    | true =>
      refine ⟨s.host, by simp [hbforb], rfl, rfl, Or.inr ?_⟩
      apply hdisc_ans; right; rw [hrt_src]; exact hbforb_iff.mp rfl
    | false =>
      have hnf : ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) h.source.bv :=
        fun hf => by have := hbforb_iff.mpr hf; cases this
      let slotU : Usize := core.num.Usize.saturating_sub s.host.icmp.size v4.HEADER
      have hslot_val : slotU.val = s.host.icmp.size.val - 20 := by
        rw [CodecMeaning.usize_sat_sub_val, hhdr4]; rfl
      let maxU : Usize := UScalar.cast .Usize s.host.payload_max.1
      have hmax_val : maxU.val = c.mtu.val - 20 := by
        rw [UScalar.cast_val_eq, hinv.pmax.1]
        have hnb : 65536 ≤ 2 ^ UScalarTy.Usize.numBits := by
          cases System.Platform.numBits_eq with
          | inl h => simp [UScalarTy.numBits, h]
          | inr h => simp [UScalarTy.numBits, h]
        exact Nat.mod_eq_of_lt (by omega)
      let mostU : Usize := if maxU < slotU then maxU else slotU
      have hmost_op : (if maxU < slotU then ok maxU else ok slotU) = ok mostU := by
        dsimp only [mostU]; split_ifs <;> rfl
      have hmost_val : mostU.val = c.mtu.val - 20 := by
        dsimp only [mostU]; split_ifs with hlt
        · exact hmax_val
        · have : slotU.val ≤ maxU.val := by scalar_tac
          omega
      let roomU : Usize := core.num.Usize.saturating_sub mostU 8#usize
      have hroom_val : roomU.val = c.mtu.val - 28 := by
        rw [CodecMeaning.usize_sat_sub_val, hmost_val]; change (c.mtu.val - 20) - 8 = c.mtu.val - 28; omega
      obtain ⟨data1, hdata1_op, hdata1_le, hdata1_rel⟩ :
          ∃ data1 : Slice U8,
            (if Slice.len data > roomU then
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU }
             else ok data) = ok data1 ∧
            data1.length ≤ c.mtu.val - 28 ∧
            (if data.length ≤ c.mtu.val - 28 then wire data1.val = wire data.val
             else wire data1.val <+: wire data.val ∧ data1.length = c.mtu.val - 28) := by
        by_cases hgt : Slice.len data > roomU
        · have hgt' : c.mtu.val - 28 < data.length := by
            have : roomU.val < (Slice.len data).val := hgt
            simpa [Slice.len, Slice.length, hroom_val] using this
          obtain ⟨d1, hd1, hd1_eq, hd1_len⟩ := ok_of_spec (show
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
                { «end» := roomU } ⦃ sl => sl.val = data.val.slice 0 roomU.val ∧ sl.length = roomU.val ⦄ by
            step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
          refine ⟨d1, by simp only [hgt, ↓reduceIte, hd1], by omega, ?_⟩
          simp only [show ¬ data.length ≤ c.mtu.val - 28 by omega, ↓reduceIte]
          refine ⟨?_, by omega⟩
          rw [hd1_eq, List.slice, List.drop_zero, wire_take]; exact List.take_prefix _ _
        · have hle' : data.length ≤ c.mtu.val - 28 := by
            have : ¬ (roomU.val < (Slice.len data).val) := hgt
            change ¬ roomU.val < data.length at this; omega
          exact ⟨data, by simp only [hgt, ↓reduceIte], hle', by simp only [hle', ↓reduceIte]⟩
      obtain ⟨h', hv4s, _, _, _, _, _, _, _, hlim', _, hnow', _, _, _, _, _, _, _, _, _, _, hsend_res⟩ :=
        v4_send_spec mem c e4 e6 g4 g6 s q hinv h.destination h.source (.V4EchoReply req) data1
          (.echoReply 0 req.identifier.bv req.sequence.bv (wire data1.val)) rfl trivial
          (by have : data1.length ≤ 65535 := by omega
              have : (65563 : Nat) ≤ Usize.max := by scalar_tac
              omega)
      have hdir_run : (do
          let b ← v4.reply_target_forbidden mem s.host h.source
          if b then ok s.host
          else
            let slot ← lift (core.num.Usize.saturating_sub s.host.icmp.size v4.HEADER)
            let (i2, _) := s.host.payload_max
            let max ← lift (UScalar.cast .Usize i2)
            let most ← if max < slot then ok max else ok slot
            let room ← lift (core.num.Usize.saturating_sub most 8#usize)
            let data1 ← if Slice.len data > room then
                core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := room }
              else ok data
            v4.send mem s.host (h.destination, h.source) (.V4EchoReply req) data1) = ok h' := by
        rw [hbforb, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
        cases hpm : s.host.payload_max with
        | mk p4 p6 =>
          have hmost_op' : (if (UScalar.cast .Usize p4 : Usize) < slotU then ok (UScalar.cast .Usize p4 : Usize) else ok slotU) = ok mostU := by
            simpa [maxU, hpm] using hmost_op
          dsimp only
          rw [hmost_op', bind_ok, hdata1_op, bind_ok, hv4s]
      rcases hsend_res with ⟨hfail, hinv'⟩ |
        ⟨nh, f, out, _, _, _, hcar, hwhole_o, hihl_o, htos_o, htot_o, _, _, _, _, httl_o, hpr_o,
         hsrc_o, hdst_o, _, hx_o, _, hf_len, _, _, hinv'⟩
      · rcases hfail with hgt_mtu | hnone | hfull
        · omega
        · -- `hop4For = none`: exhibit pure witness `out` via `direct_echo_reply_witness`!
          obtain ⟨out, bout, henc_w, hwh_w, hihl_w, htl_w, htos_w, httl_w, hpr_w, hsrc_w, hdst_w, hx_w⟩ :=
            direct_echo_reply_witness h.destination h.source c.hop_limit req.identifier.bv req.sequence.bv (wire data1.val)
              (by rw [wire_length]; omega)
          obtain ⟨hmay_w, hndir_w, h0w, h127w, hlimw, hmcw, hcew⟩ :=
            hmay_send_of h.source out hnf httl_w hsrc_w hdst_w
          have hrep_w : EchoReplyFor (addr4 (spec_c.getD []))
              (some (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
            rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
            simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
            refine ⟨⟨bout, henc_w⟩, hwh_w, by rw [httl_w]; exact hinv.cfgOk.2.2.1,
              hnsrc0, h0w, h127w, hlimw, hmcw, hcew,
              0, req.identifier.bv, req.sequence.bv, (payload4 w).drop 8, wire data1.val,
              by rw [hdm_pay]; exact hmean_echo, by rw [hsrc_w, hspec_bv], hpr_w, hx_w, ?_, hrrr_src out hdst_w⟩
            rw [hihl_w, hdl_eq]
            by_cases hle : data.length ≤ c.mtu.val - 28
            · simp only [show 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
              simp only [hle, ↓reduceIte] at hdata1_rel; rw [hdata1_rel, hdata_w]
            · simp only [show ¬ 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
              simp only [hle, ↓reduceIte] at hdata1_rel
              exact ⟨by rw [← hdata_w]; exact hdata1_rel.1, by rw [htl_w, wire_length]; change 28 + data1.length = _; omega⟩
          have hnofh : ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (key4Datagram out) hop := by
            have hk_eq : key4Datagram out = ⟨false, natBytes 4 h.destination.val, natBytes 4 h.source.val, 0⟩ := by
              unfold key4Datagram; rw [hsrc_w, hdst_w, htos_w]; rfl
            rw [hk_eq]
            have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths h.destination h.source 0#u8
            rw [hnone] at hfh; exact hfh
          refine ⟨h', hdir_run, congrArg icmp.Limit.last hlim', hnow', Or.inr ⟨.reply out, [], ?_, ?_⟩⟩
          · exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
                by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
                  Or.inl ⟨out, rfl, hmay_w, hndir_w, hrep_w⟩⟩,
                Or.inr ⟨rfl, hnofh⟩, rfl⟩,
              fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
          · have : { q with owed := q.owed ++ [] } = q := by cases q; simp
            rw [this]; exact hinv'
        · -- Queue full: `0 < s.host.icmp.len.val`!
          exact ⟨h', hdir_run, congrArg icmp.Limit.last hlim', hnow', Or.inl ⟨by omega, hinv'⟩⟩
      · -- Reply frame `f` queued!
        obtain ⟨hmay_o, hndir_o, h0o, h127o, hlimo, hmco, hceo⟩ :=
          hmay_send_of h.source out hnf httl_o hsrc_o hdst_o
        have hrep_o : EchoReplyFor (addr4 (spec_c.getD []))
            (some (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
          rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
          simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
          refine ⟨⟨f.bytes, hcar.1⟩, hwhole_o, by rw [httl_o]; exact hinv.cfgOk.2.2.1,
            hnsrc0, h0o, h127o, hlimo, hmco, hceo,
            0, req.identifier.bv, req.sequence.bv, (payload4 w).drop 8, wire data1.val,
            by rw [hdm_pay]; exact hmean_echo, by rw [hsrc_o, hspec_bv], hpr_o, hx_o, ?_, hrrr_src out hdst_o⟩
          rw [hihl_o, hdl_eq]
          by_cases hle : data.length ≤ c.mtu.val - 28
          · simp only [show 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
            simp only [hle, ↓reduceIte] at hdata1_rel; rw [hdata1_rel, hdata_w]
          · simp only [show ¬ 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
            simp only [hle, ↓reduceIte] at hdata1_rel
            exact ⟨by rw [← hdata_w]; exact hdata1_rel.1, by rw [htot_o, hdata1_rel.2]; omega⟩
        refine ⟨h', hdir_run, congrArg icmp.Limit.last hlim', hnow', Or.inr ⟨.reply out, [f], ?_, hinv'⟩⟩
        exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
          ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
            by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
            ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
              Or.inl ⟨out, rfl, hmay_o, hndir_o, hrep_o⟩⟩,
            Or.inl ⟨Or.inl ⟨f, rfl, hcar, by
              rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
              simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
              omega⟩, fun h => by cases h⟩, rfl⟩,
          fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
  -- Now dispatch `h.header_len > 20` vs `h.header_len = 20`:
  by_cases hgt20 : h.header_len > v4.HEADER
  · have hhl_le_p : h.header_len.val ≤ p.length := by omega
    have h20 : (v4.HEADER).val = 20 := by rw [hhdr4]; rfl
    have h20_le : 20 ≤ h.header_len.val := by
      rw [hhl]; unfold v4HeaderLen; have := hw.2.2.1; omega
    obtain ⟨opts, hopts, hopts_eq, hopts_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
          { start := v4.HEADER, «end» := h.header_len } ⦃ sl =>
          sl.val = p.val.slice 20 h.header_len.val ∧ sl.length = h.header_len.val - 20 ⦄ by
      rw [hhdr4]; step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hopts_w : wire opts.val = slice w 20 (v4HeaderLen w - 20) := by
      rw [hopts_eq, hw_eq, hhl]; unfold slice List.slice; rw [wire_take, wire_drop]
    obtain ⟨orsr, horsr, hrsr_spec⟩ := ok_of_spec
      (reverse_source_route_spec w hw hclean d_m hdm h.source hsrc opts hopts_w)
    cases orsr with
    | none =>
      obtain ⟨hrt_src, hrrr_src⟩ := hrsr_spec
      obtain ⟨h', hdir_run, hlim', hnow', hres⟩ := hdirect_path hrt_src hrrr_src
      refine ⟨h', ?_, hlim', hnow', hres⟩
      unfold v4.echo; simp only [hs24, hs0, hi1, hdata, hgt20, hopts, horsr, ↓reduceIte, bind_ok]
      exact hdir_run
    | some rtuple =>
      rcases rtuple with ⟨opt_kind, dst, hops, cnt⟩
      obtain ⟨hk_sr, hcnt_pos_r, hcnt_le9_r, hrt_dst, hrrr_dst⟩ := hrsr_spec
      obtain ⟨bforb, hbforb, hbforb_iff⟩ := ok_of_spec
        (reply_target_forbidden_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq dst)
      cases bforb with
      | true =>
        refine ⟨s.host, ?_, rfl, rfl, Or.inr ?_⟩
        · unfold v4.echo; simp only [hs24, hs0, hi1, hdata, hgt20, hopts, horsr, ↓reduceIte, bind_ok]
          change (do let b ← v4.reply_target_forbidden mem s.host dst; if b = true then ok s.host else _) = ok s.host
          simp only [hbforb, ↓reduceIte, bind_ok]
        · apply hdisc_ans; right; rw [hrt_dst]; exact hbforb_iff.mp rfl
      | false =>
        have hnf : ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) dst.bv :=
          fun hf => by have := hbforb_iff.mpr hf; cases this
        let route : v4.ReturnRoute := { opt_kind := opt_kind, dst := dst, hops := hops, count := cnt }
        obtain ⟨h', hsend_r, hlim', hnow', hres_r⟩ :=
          send_echo_with_route_spec mem c e4 e6 g4 g6 s q hinv hcnt_pos h.destination route
            hk_sr hcnt_pos_r hcnt_le9_r req data
        have hecho_run : v4.echo mem s.host h req p = ok h' := by
          unfold v4.echo
          simp only [hs24, hs0, hi1, hdata, hgt20, hopts, horsr, ↓reduceIte, bind_ok]
          change (do let b ← v4.reply_target_forbidden mem s.host dst; if b = true then ok s.host else v4.send_echo_with_route mem s.host h.destination route req data) = ok h'
          simp only [hbforb, Bool.false_eq_true, ↓reduceIte, bind_ok]
          exact hsend_r
        let hdr_len := 20 + (4 + cnt.val * 4)
        let room := c.mtu.val - hdr_len - 8
        rcases hres_r with ⟨hnone, rfl⟩ | ⟨hfull, rfl⟩ |
          ⟨nh, f, out, pay_w, _, hfle, _, hcar, hwh_o, hihl_o, htos_o, htot_o, httl_o, hpr_o,
           hsrc_o, hdst_o, hx_o, hpay_rel, hopt_mem, _, hinv'⟩
        · -- `hop4For = none`: exhibit pure witness `out` via `route_echo_reply_witness`!
          let pay_w : Bytes := (wire data.val).take room
          have hpay_len_w : pay_w.length ≤ room := by simp [pay_w]
          have h9_hops : hops.val.length = 9 := hops.property.trans (by rfl)
          obtain ⟨out, bout, henc_w, hwh_w, hihl_w, htl_w, htos_w, httl_w, hpr_w, hsrc_w, hdst_w, hx_w, hopt_w⟩ :=
            route_echo_reply_witness h.destination opt_kind hk_sr dst (hops.val.take cnt.val)
              (by rw [List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]; exact hcnt_pos_r)
              (by rw [List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]; exact hcnt_le9_r)
              c.hop_limit req.identifier.bv req.sequence.bv pay_w
              (by rw [List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]; omega)
          obtain ⟨hmay_w, hndir_w, h0w, h127w, hlimw, hmcw, hcew⟩ :=
            hmay_send_of dst out hnf httl_w hsrc_w hdst_w
          have hihl_mul : out.header.ihl.toNat * 4 = hdr_len := by
            rw [hihl_w, List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]; dsimp only [hdr_len]; omega
          have hrep_w : EchoReplyFor (addr4 (spec_c.getD []))
              (some (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
            rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
            simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
            refine ⟨⟨bout, henc_w⟩, hwh_w, by rw [httl_w]; have := hinv.cfgOk.2.2.1; omega,
              hnsrc0, h0w, h127w, hlimw, hmcw, hcew,
              0, req.identifier.bv, req.sequence.bv, (payload4 w).drop 8, pay_w,
              by rw [hdm_pay]; exact hmean_echo, by rw [hsrc_w, hspec_bv], hpr_w, hx_w, ?_, hrrr_dst out hdst_w hopt_w⟩
            rw [hihl_mul, hdl_eq]
            by_cases hle : data.length ≤ room
            · simp only [show hdr_len + 8 + data.length ≤ c.mtu.val by dsimp only [room, hdr_len] at hle ⊢; omega, ↓reduceIte]
              dsimp only [pay_w]; rw [List.take_of_length_le (by rw [wire_length]; exact hle), hdata_w]
            · simp only [show ¬ hdr_len + 8 + data.length ≤ c.mtu.val by dsimp only [room, hdr_len] at hle ⊢; omega, ↓reduceIte]
              refine ⟨by dsimp only [pay_w]; rw [← hdata_w]; exact List.take_prefix _ _, ?_⟩
              rw [htl_w, List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]
              simp only [pay_w, List.length_take, wire_length]
              have hmin_r : min room data.length = room := Nat.min_eq_left (by omega)
              rw [hmin_r]; dsimp only [room, hdr_len]; omega
          have hnofh : ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (key4Datagram out) hop := by
            have hk_eq : key4Datagram out = ⟨false, natBytes 4 h.destination.val, natBytes 4 dst.val, 0⟩ := by
              unfold key4Datagram; rw [hsrc_w, hdst_w, htos_w]; rfl
            rw [hk_eq]
            have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths h.destination dst 0#u8
            rw [hnone] at hfh; exact hfh
          refine ⟨s.host, hecho_run, hlim', hnow', Or.inr ⟨.reply out, [], ?_, ?_⟩⟩
          · exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
                by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
                  Or.inl ⟨out, rfl, hmay_w, hndir_w, hrep_w⟩⟩,
                Or.inr ⟨rfl, hnofh⟩, rfl⟩,
              fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
          · have : { q with owed := q.owed ++ [] } = q := by cases q; simp
            rw [this]; exact hinv
        · exact ⟨s.host, hecho_run, hlim', hnow', Or.inl ⟨hfull, hinv⟩⟩
        · -- Source-routed reply frame `f` queued!
          obtain ⟨hmay_o, hndir_o, h0o, h127o, hlimo, hmco, hceo⟩ :=
            hmay_send_of dst out hnf httl_o hsrc_o hdst_o
          have hihl_mul : out.header.ihl.toNat * 4 = hdr_len := by
            rw [hihl_o]; dsimp only [route, hdr_len]; omega
          have hrep_o : EchoReplyFor (addr4 (spec_c.getD []))
              (some (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
            rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
            simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
            refine ⟨⟨f.bytes, hcar.1⟩, hwh_o, by rw [httl_o]; have := hinv.cfgOk.2.2.1; omega,
              hnsrc0, h0o, h127o, hlimo, hmco, hceo,
              0, req.identifier.bv, req.sequence.bv, (payload4 w).drop 8, pay_w,
              by rw [hdm_pay]; exact hmean_echo, by rw [hsrc_o, hspec_bv], hpr_o, hx_o, ?_, hrrr_dst out hdst_o hopt_mem⟩
            rw [hihl_mul, hdl_eq]
            by_cases hle : data.length ≤ room
            · simp only [show hdr_len + 8 + data.length ≤ c.mtu.val by dsimp only [room, hdr_len] at hle ⊢; omega, ↓reduceIte]
              have hle' : data.length ≤ c.mtu.val - (20 + (4 + route.count.val * 4)) - 8 := hle
              simp only [hle', ↓reduceIte] at hpay_rel; rw [hpay_rel, hdata_w]
            · simp only [show ¬ hdr_len + 8 + data.length ≤ c.mtu.val by dsimp only [room, hdr_len] at hle ⊢; omega, ↓reduceIte]
              have hle' : ¬ data.length ≤ c.mtu.val - (20 + (4 + route.count.val * 4)) - 8 := hle
              simp only [hle', ↓reduceIte] at hpay_rel
              exact ⟨by rw [← hdata_w]; exact hpay_rel.1, by rw [htot_o, hpay_rel.2]; dsimp only [route, room, hdr_len]; omega⟩
          refine ⟨h', hecho_run, hlim', hnow', Or.inr ⟨.reply out, [f], ?_, hinv'⟩⟩
          exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
            ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
              by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
              ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
                Or.inl ⟨out, rfl, hmay_o, hndir_o, hrep_o⟩⟩,
              Or.inl ⟨Or.inl ⟨f, rfl, hcar, by
                rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
                simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
                exact hfle⟩, fun h => by cases h⟩, rfl⟩,
            fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
  · -- `h.header_len = 20`: no IPv4 options at all!
    have hhl20 : v4HeaderLen w = 20 := by
      have : h.header_len.val ≤ 20 := by
        have : ¬ (20 < h.header_len.val) := by intro hc; exact hgt20 (by rw [hhdr4]; scalar_tac)
        omega
      have : 20 ≤ v4HeaderLen w := by unfold v4HeaderLen; have := hw.2.2.1; omega
      omega
    have hno_opts : d_m.header.options = [] := by
      unfold ipv4Meaning at hdm; dsimp only at hdm
      rw [hhl20] at hdm
      simp only [Nat.sub_self, slice, List.take_zero, frameIpv4Options, interpretAll] at hdm
      split at hdm
      · injection hdm with hd; subst hd; rfl
      · cases hdm
    have hrt_src : v4ReplyTarget d_m = h.source.bv := by unfold v4ReplyTarget; rw [hno_opts, hsrc_dm]; rfl
    have hrrr_src : ∀ out : Ipv4Datagram, out.header.dst = h.source.bv → ReturnRouteRule d_m out := by
      intro out hout; unfold ReturnRouteRule; rw [hno_opts, hsrc_dm]; exact hout
    obtain ⟨h', hdir_run, hlim', hnow', hres⟩ := hdirect_path hrt_src hrrr_src
    refine ⟨h', ?_, hlim', hnow', hres⟩
    unfold v4.echo; simp only [hs24, hs0, hi1, hdata, hgt20, ↓reduceIte, bind_ok]
    exact hdir_run

private theorem valid_icmp4_meaning (m : List UInt8) (h8 : 8 ≤ m.length)
    (hk : (icmpError4 (byteAt m 0) = true ∧ byteAt m 0 ≠ 4) ∨ byteAt m 0 = 0 ∨ byteAt m 0 = 8 ∨
      ((byteAt m 0 = 13 ∨ byteAt m 0 = 14) ∧ 20 ≤ m.length) ∨
      ((byteAt m 0 = 17 ∨ byteAt m 0 = 18) ∧ 12 ≤ m.length)) :
    ∃ x, icmp4Meaning m = some x := by
  have hmin : ¬ m.length < icmp4MinLength (icmpType m) := by
    unfold icmp4MinLength icmpType
    split
    · rename_i h13
      rcases hk with ⟨he, _⟩ | h | h | ⟨_, h20⟩ | ⟨h, _⟩
      · simp [icmpError4] at he; omega
      · omega
      · omega
      · omega
      · omega
    · split
      · rename_i h17
        rcases hk with ⟨he, _⟩ | h | h | ⟨h, _⟩ | ⟨_, h12⟩
        · simp [icmpError4] at he; omega
        · omega
        · omega
        · omega
        · omega
      · omega
  unfold icmp4Meaning
  simp only [hmin, ↓reduceIte]
  by_cases h0 : icmpType m = 0; · simp [h0]
  simp only [h0, ↓reduceIte]
  by_cases h3 : icmpType m = 3; · simp [h3]
  simp only [h3, ↓reduceIte]
  by_cases h4 : icmpType m = 4; · simp [h4]
  simp only [h4, ↓reduceIte]
  by_cases h5 : icmpType m = 5; · simp [h5]
  simp only [h5, ↓reduceIte]
  by_cases h8' : icmpType m = 8; · simp [h8']
  simp only [h8', ↓reduceIte]
  by_cases h11 : icmpType m = 11; · simp [h11]
  simp only [h11, ↓reduceIte]
  by_cases h12 : icmpType m = 12; · simp [h12]
  simp only [h12, ↓reduceIte]
  by_cases h13 : icmpType m = 13; · simp [h13]
  simp only [h13, ↓reduceIte]
  by_cases h14 : icmpType m = 14; · simp [h14]
  simp only [h14, ↓reduceIte]
  by_cases h15 : icmpType m = 15; · simp [h15]
  simp only [h15, ↓reduceIte]
  by_cases h16 : icmpType m = 16; · simp [h16]
  simp only [h16, ↓reduceIte]; exact ⟨_, rfl⟩

private theorem match_cast_not : ∀ (c : v4.Cast4), c ≠ .Not →
    (match c with
     | .Ours => ok false
     | .Broadcast => ok false
     | .Multicast => ok false
     | .Not => ok true) = ok false
  | .Ours, _ => rfl
  | .Broadcast, _ => rfl
  | .Multicast, _ => rfl
  | .Not, h => absurd rfl h

private theorem ipInv_with_now {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (now' : U64) (hge : s.host.now.val ≤ now'.val) :
    IpInv mem c e4 e6 g4 g6 { s with host := { s.host with now := now' } } q :=
  { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
    pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
    groups4 := hinv.groups4, groups6 := hinv.groups6,
    last4 := hinv.last4, last4Redir := hinv.last4Redir,
    last6 := hinv.last6, reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
    owed := hinv.owed, icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize,
    owedOk := hinv.owedOk, limit := hinv.limit, limit4 := hinv.limit4,
    limitNow := Nat.le_trans hinv.limitNow hge, paths := hinv.paths,
    sent4Atomic := hinv.sent4Atomic, noIpsec := hinv.noIpsec, defaults := hinv.defaults }

private theorem v4_is_icmp_error_spec (m : Slice U8) :
    v4.is_icmp_error m =
      ok (decide (0 < m.length ∧
        (byteAt (wire m.val) 0 = 3 ∨ byteAt (wire m.val) 0 = 4 ∨
         byteAt (wire m.val) 0 = 5 ∨ byteAt (wire m.val) 0 = 11 ∨ byteAt (wire m.val) 0 = 12))) := by
  unfold v4.is_icmp_error
  obtain ⟨emp, hemp, hemp_iff⟩ := ok_of_spec (show core.slice.Slice.is_empty m ⦃ b => b = true ↔ m.length = 0 ⦄ by
    unfold core.slice.Slice.is_empty; simp [Slice.len, Slice.length, WP.spec_ok])
  rw [hemp, bind_ok]
  cases emp with
  | true =>
    have h0 : m.length = 0 := hemp_iff.mp rfl
    simp [h0]
  | false =>
    have hpos : 0 < m.length := by
      have : m.length ≠ 0 := fun e => by have := hemp_iff.mpr e; cases this
      omega
    obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (show Slice.index_usize m 0#usize ⦃ b => b = m.val[0]'(by simpa [Slice.length] using hpos) ⦄ by
      step as ⟨b, hb⟩; exact hb)
    have hba0 : byteAt (wire m.val) 0 = b0.val := by
      rw [hb0v]; unfold byteAt wire
      simp [List.getElem?_eq_getElem (show 0 < m.val.length by simpa [Slice.length] using hpos)]
    simp only [Bool.false_eq_true, ↓reduceIte, hb0, bind_ok, hpos, true_and, hba0]
    cases hb : b0 with
    | mk bv =>
      have hbv : b0.val = bv.toNat := by rw [hb]; rfl
      by_cases h3 : bv = 3#8
      · subst h3; simp [show (3#8#uscalar : U8).val = 3 from rfl]
      by_cases h4 : bv = 4#8
      · subst h4; simp [show (4#8#uscalar : U8).val = 4 from rfl]
      by_cases h5 : bv = 5#8
      · subst h5; simp [show (5#8#uscalar : U8).val = 5 from rfl]
      by_cases h11 : bv = 11#8
      · subst h11; simp [show (11#8#uscalar : U8).val = 11 from rfl]
      by_cases h12 : bv = 12#8
      · subst h12; simp [show (12#8#uscalar : U8).val = 12 from rfl]
      have hne : bv.toNat ≠ 3 ∧ bv.toNat ≠ 4 ∧ bv.toNat ≠ 5 ∧ bv.toNat ≠ 11 ∧ bv.toNat ≠ 12 :=
        ⟨fun e => h3 (BitVec.eq_of_toNat_eq e), fun e => h4 (BitVec.eq_of_toNat_eq e),
         fun e => h5 (BitVec.eq_of_toNat_eq e), fun e => h11 (BitVec.eq_of_toNat_eq e),
         fun e => h12 (BitVec.eq_of_toNat_eq e)⟩
      have hbv_eq : (bv#uscalar : U8).val = bv.toNat := rfl
      rw [hbv_eq, show decide (bv.toNat = 3 ∨ bv.toNat = 4 ∨ bv.toNat = 5 ∨ bv.toNat = 11 ∨ bv.toNat = 12) = false by
        simp [hne]]
      split <;> (try rfl) <;>
        (rename_i heq; have hbv := congrArg UScalar.bv heq;
         first | exact absurd hbv h3 | exact absurd hbv h4 | exact absurd hbv h5 | exact absurd hbv h11 | exact absurd hbv h12)

/-- Helper for `Answer4` on an accepted ICMPv4 message with `kind ∈ {3, 11, 12}`
(unconditional, handling `Icmp4HasError .shortQuote`, `quotedProtocol = none`,
and `quotedProtocol = some pr` including `pr = 1`). -/
private theorem answer4_of_error_kind
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (t : Nat) (st : HostPaths) (w : List UInt8) (link : StackBoundary.LinkCast)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (spec_c : Option (List UInt8)) (hspec_c : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec_c)
    (hown_c : (∃ a, (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress a) →
      (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress (addr4 (spec_c.getD [])))
    (hdst_c : ¬ (v4IsLimitedBroadcast d_m.header.dst ∨ v4IsZeroBroadcast d_m.header.dst ∨
      (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast d_m.header.dst ∨
      v4IsMulticast d_m.header.dst) ∧ ¬ v4IsThisNetwork d_m.header.dst →
      addr4 (spec_c.getD []) = d_m.header.dst)
    (h8 : 8 ≤ (payload4 w).length)
    (htk : byteAt (payload4 w) 0 = 3 ∨ byteAt (payload4 w) 0 = 11 ∨ byteAt (payload4 w) 0 = 12) :
    ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t st w link act [] st := by
  by_cases hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) w link
  · by_cases herr : ∃ e, Icmp4HasError d_m.payload e
    · exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun hne => False.elim (let ⟨e, he⟩ := herr; hne e he),
        fun _ => ⟨rfl, rfl, rfl⟩⟩, fun h => absurd hia h⟩⟩
    · let q0 := (payload4 w).drop 8
      cases hqp : quotedProtocol q0 with
      | none =>
        rcases htk with h3 | h11 | h12
        · have hmn : icmp4Meaning d_m.payload = some (.destinationUnreachable
              (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (if icmpCode (payload4 w) = 4 then some (BitVec.ofNat 16 (be16 (payload4 w) 6)) else none) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h3, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            ⟨_, spec_c, hmn, hspec_c, false, none, none, 0, 0,
              ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩, rfl, rfl⟩,
            fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
        · have hmn : icmp4Meaning d_m.payload = some (.timeExceeded
              (BitVec.ofNat 8 (icmpCode (payload4 w))) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h11, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            ⟨_, spec_c, hmn, hspec_c, false, none, none, 0, 0,
              ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩, rfl, rfl⟩,
            fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
        · have hmn : icmp4Meaning d_m.payload = some (.parameterProblem
              (BitVec.ofNat 8 (icmpCode (payload4 w))) (BitVec.ofNat 8 (byteAt (payload4 w) 4)) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h12, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            ⟨_, spec_c, hmn, hspec_c, false, none, none, 0, 0,
              ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩, rfl, rfl⟩,
            fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
      | some pr =>
        rcases htk with h3 | h11 | h12
        · have hmn : icmp4Meaning d_m.payload = some (.destinationUnreachable
              (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (if icmpCode (payload4 w) = 4 then some (BitVec.ofNat 16 (be16 (payload4 w) 6)) else none) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h3, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.toTransport pr (.destinationUnreachable (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (if icmpCode (payload4 w) = 4 then some (BitVec.ofNat 16 (be16 (payload4 w) 6)) else none) q0),
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨_, spec_c, hmn, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩, rfl, ?_⟩,
              fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
          split_ifs <;> simp [TooBigReceived4, hostOf, RfcFormIpReading.ipHostOf]
        · have hmn : icmp4Meaning d_m.payload = some (.timeExceeded
              (BitVec.ofNat 8 (icmpCode (payload4 w))) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h11, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.toTransport pr (.timeExceeded (BitVec.ofNat 8 (icmpCode (payload4 w))) q0),
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨_, spec_c, hmn, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩, rfl, rfl⟩,
              fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
        · have hmn : icmp4Meaning d_m.payload = some (.parameterProblem
              (BitVec.ofNat 8 (icmpCode (payload4 w))) (BitVec.ofNat 8 (byteAt (payload4 w) 4)) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h12, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.toTransport pr (.parameterProblem (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (BitVec.ofNat 8 (byteAt (payload4 w) 4)) q0),
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨_, spec_c, hmn, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩, rfl, rfl⟩,
              fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
  · exact ⟨.discard, ⟨fun h => absurd h hia, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩

/-- Unconditional IPv4 whole-datagram delivery (`v4.deliver`): non-ICMP transport
datagrams and ICMP errors ALWAYS refine `Whole.Step.recv4`/`Whole.Step.icmp4`
(never bailing out on `icmp.len > 0`); only Echo Request and Redirect can hit
the `0 < s.host.icmp.len.val` bail-out disjunct (both have `v4Protocol = 1`,
matching Form 2 `controlOnly`). -/
theorem v4_deliver_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (hot : v4.taken p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hclean : Clean4 (wire p.val))
    (hwh : Whole4 (wire p.val))
    (hmean_ex : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val))
    (htl : h.total_len.val = v4TotalLength (wire p.val))
    (httl : h.ttl.val = v4Ttl (wire p.val))
    (hpr : h.protocol.val = v4Protocol (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val))
    (hdst : h.destination.val = v4Dst (wire p.val))
    (hcast_ne : cast ≠ .Not)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (hbc : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination)
    (hmc : cast = .Multicast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ h.destination.val / 2 ^ 28 = 14 ∧ IsGroup4 g4 h.destination ∧ ¬ IsLocal4 e4 h.destination ∧ ¬ IsBcast4 e4 h.destination) :
    ∃ a h', v4.deliver mem s.host now h { cast := cast, link := link } p = ok (a, h') ∧
      (match a with | .Refused _ | .Held => False | _ => True) ∧
      ((∃ e q',
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q' ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [.input (.ipv4 (wire p.val) (castOf link))] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
          (match a with
           | .Done => (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = []
           | .Up u => ∃ u', (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [u'] ∧ ReadUp4 u u'
           | _ => False) ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
          ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = none ∨
           (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some t) ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
          h'.limit.last = s.host.limit.last ∧
          q'.sent4 = q.sent4 ∧
          q'.errors6 = q.errors6) ∨
       (a = .Done ∧ 0 < s.host.icmp.len.val ∧ v4Protocol (wire p.val) = 1 ∧
        IpInv mem c e4 e6 g4 g6 { s with host := h' } q ∧ h'.limit.last = s.host.limit.last)) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hacc : Accepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := ⟨hwf, hwh, haddr, hclean⟩
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  by_cases hp1 : h.protocol = 1#u8
  · -- ICMPv4 path (`v4.icmp`)!
    have hp1v : v4Protocol (wire p.val) = 1 := by rw [← hpr, hp1]; rfl
    obtain ⟨eff, host1, htick, heff_val, hhost1_eq⟩ := host_tick_val mem s.host now
    have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val]; exact Nat.le_max_left _ _
    have hinv1 : IpInv mem c e4 e6 g4 g6 { s with host := host1 } q := by
      rw [hhost1_eq]; exact ipInv_with_now hinv eff heff_ge
    have hr4z : host1.routes4_len = 0#usize := by rw [hhost1_eq]; exact hinv.defaults.2.1
    have hhl_tl : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.2.2.2.1
    have htl_le : v4TotalLength (wire p.val) ≤ p.length := by rw [← hlen]; exact hwf.2.2.2.2.1
    obtain ⟨msg, hmsg_op, hmsg_eq, hmsg_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
          { start := h.header_len, «end» := h.total_len } ⦃ sl =>
          sl.val = p.val.slice h.header_len.val h.total_len.val ∧
          sl.length = h.total_len.val - h.header_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hmsg_w : wire msg.val = payload4 (wire p.val) := by
      rw [hmsg_eq, hhl, htl]; unfold payload4 slice v4HeaderLen
      simp only [List.slice, wire_take, wire_drop]
    have hmsg_wlen : (payload4 (wire p.val)).length = msg.length := by
      rw [← hmsg_w, wire_length]
    obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
    have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire p.val)) := by
      rw [← hmsg_w]; exact hcsum_iff
    have hdeliv_prefix : v4.deliver mem s.host now h { cast := cast, link := link } p =
        (if (Slice.len msg < 8#usize) || (csum != 0#u16) then ok (fictionet_core.layer.Arrival.Done, host1)
         else do
           let kind ← Slice.index_usize msg 0#usize
           let code ← Slice.index_usize msg 1#usize
           if kind = 8#u8 then do
             let b ← match cast with | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false | .Not => ok false
             if (code = 0#u8) && b then do
               let i2 ← Slice.index_usize msg 4#usize
               let i3 ← Slice.index_usize msg 5#usize
               let i4 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3]))
               let i5 ← Slice.index_usize msg 6#usize
               let i6 ← Slice.index_usize msg 7#usize
               let i7 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6]))
               let host3 ← v4.echo mem host1 h { identifier := i4, sequence := i7 } p
               ok (fictionet_core.layer.Arrival.Done, host3)
             else ok (fictionet_core.layer.Arrival.Done, host1)
           else if kind = 5#u8 then do
             let host3 ← v4.handle_redirect mem host1 h.source msg
             ok (fictionet_core.layer.Arrival.Done, host3)
           else if ((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8) then ok (fictionet_core.layer.Arrival.Done, host1)
           else do
             let o1 ← v4.quoted mem host1 h { cast := cast, link := link } p
             match o1 with
             | none => ok (fictionet_core.layer.Arrival.Done, host1)
             | some e => ok (fictionet_core.layer.Arrival.Up e, host1)) := by
      unfold v4.deliver v4.icmp
      simp only [hicmp_n, hp1, ↓reduceIte, hot, bind_ok, htick]
      dsimp
      simp only [hr4z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, hmsg_op, hcsum_op]
    by_cases hbad : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
    · -- Short message or bad checksum → `¬ IcmpAccepted4`!
      have hnia : ¬ IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := by
        intro hia
        obtain ⟨hcv, h8, _⟩ := hia.2.2 none
        unfold control4 at hcv h8; rw [hmsg_wlen] at h8
        have hlt8_f : ¬ (Slice.len msg < 8#usize) := by
          change ¬ (msg.length < 8); omega
        have hcs0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
        simp [hlt8_f, hcs0] at hbad
      refine ⟨.Done, host1, by rw [hdeliv_prefix, hbad]; simp only [↓reduceIte], trivial, Or.inl ?_⟩
      refine ⟨.icmp4 t (wire p.val) (castOf link) .none .discard [], q,
        ⟨hp1v, hacc, fun h => hnia h.1, q.paths,
          ⟨fun h => absurd h hnia, fun _ => ⟨rfl, rfl, rfl⟩⟩, by cases q; simp⟩,
        rfl, rfl, rfl, rfl, Or.inr rfl, hinv1, by rw [hhost1_eq], rfl, rfl⟩
    · -- Valid length ≥ 8 and valid checksum!
      have hbad_f' : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = false :=
        Bool.eq_false_iff.mpr hbad
      have hbad_f := hbad_f'
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hbad_f
      have h8m : 8 ≤ msg.length := by
        have : ¬ (msg.length < 8) := hbad_f.1; omega
      have h8 : 8 ≤ (payload4 (wire p.val)).length := by omega
      have hcv : ChecksumVerifies (payload4 (wire p.val)) :=
        hcsum_cv.mp (by rw [hbad_f.2]; rfl)
      obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
      obtain ⟨code, hcode_op, hcode_eq⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
      have hbt0 : byteAt (payload4 (wire p.val)) 0 = kind.val := by
        rw [← hmsg_w, hkind_eq]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
      have hbt1 : byteAt (payload4 (wire p.val)) 1 = code.val := by
        rw [← hmsg_w, hcode_eq]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 1 < msg.val.length by simpa [Slice.length] using (show 1 < msg.length by omega))]
      obtain ⟨d_m, hdm, hdm_pay⟩ := hmean_ex
      obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
        specDest_choice c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hwf.1 (castOf link) haddr d_m hdm
      have hlim1_eq : host1.limit.last = s.host.limit.last := by rw [hhost1_eq]
      by_cases hk8 : kind = 8#u8
      · have ht8 : byteAt (payload4 (wire p.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
        have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
          rintro ⟨_, q0, pr0, heq4, _, _⟩
          rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
        by_cases hcond8 : (code = 0#u8) ∧ cast = .Ours
        · obtain ⟨hc0_u, hcast_ours⟩ := hcond8
          have hc0 : byteAt (payload4 (wire p.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
          obtain ⟨_, hloc_d, hnl_b⟩ := hours.mp hcast_ours
          have hnl_c : castOf link ≠ .broadcast := by cases link <;> simp [castOf] at hnl_b ⊢
          obtain ⟨i2, hi2, hi2v⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
          obtain ⟨i3, hi3, hi3v⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
          obtain ⟨i5, hi5, hi5v⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
          obtain ⟨i6, hi6, hi6v⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
          let idU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3])
          let sqU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6])
          have hid_eq : idU.bv = BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 4) := by
            apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
            have hval : idU.val = i2.val * 256 + i3.val := by
              dsimp only [idU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]
              simp [Wire.beNat]
            have hbe : be16 (payload4 (wire p.val)) 4 = i2.val * 256 + i3.val := by
              rw [← hmsg_w]; unfold be16 beNat byteAt wire
              simp [List.range_succ, hi2v, hi3v,
                List.getElem?_eq_getElem (show 4 < msg.val.length by simpa [Slice.length] using (show 4 < msg.length by omega)),
                List.getElem?_eq_getElem (show 5 < msg.val.length by simpa [Slice.length] using (show 5 < msg.length by omega))]
            rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i2; have := u8_lt i3; omega)]
          have hsq_eq : sqU.bv = BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 6) := by
            apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
            have hval : sqU.val = i5.val * 256 + i6.val := by
              dsimp only [sqU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]
              simp [Wire.beNat]
            have hbe : be16 (payload4 (wire p.val)) 6 = i5.val * 256 + i6.val := by
              rw [← hmsg_w]; unfold be16 beNat byteAt wire
              simp [List.range_succ, hi5v, hi6v,
                List.getElem?_eq_getElem (show 6 < msg.val.length by simpa [Slice.length] using (show 6 < msg.length by omega)),
                List.getElem?_eq_getElem (show 7 < msg.val.length by simpa [Slice.length] using (show 7 < msg.length by omega))]
            rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i5; have := u8_lt i6; omega)]
          have hmean_echo : icmp4Meaning (payload4 (wire p.val)) =
              some (.echo 0 idU.bv sqU.bv ((payload4 (wire p.val)).drop 8)) := by
            unfold icmp4Meaning icmp4MinLength icmpType icmpCode
            rw [ht8, hc0, ← hid_eq, ← hsq_eq]
            simp [show ¬ (payload4 (wire p.val)).length < 8 by omega]
          obtain ⟨h', hecho, hlim', _, hres⟩ :=
            v4_echo_spec mem c e4 e6 g4 g6 { s with host := host1 } q hinv1
              (by rw [hhost1_eq]; exact hcnt_pos) h { identifier := idU, sequence := sqU } p
              (wire p.val) rfl hwf hwh hclean hp1v (castOf link) hnl_c haddr hloc_d
              hhl htl hsrc hdst d_m hdm hdm_pay h8 hcv ht8 hc0 hmean_echo t
          have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, h') := by
            rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hkind_op, bind_ok, hcode_op, bind_ok, hcast_ours]
            simp only [hk8, ↓reduceIte, bind_ok, hc0_u, Bool.and_self,
              hi2, hi3, hi5, hi6, lift, idU, sqU, hecho]
          rcases hres with ⟨hpos, hinv'⟩ | ⟨act, owe, hans, hinv'⟩
          · refine ⟨.Done, h', hdeliv_ok, trivial, Or.inr ⟨rfl, ?_, hp1v, hinv', hlim'.trans hlim1_eq⟩⟩
            rw [hhost1_eq] at hpos; exact hpos
          · refine ⟨.Done, h', hdeliv_ok, trivial, Or.inl ?_⟩
            refine ⟨.icmp4 t (wire p.val) (castOf link) .none act owe, { q with owed := q.owed ++ owe },
              ⟨hp1v, hacc, hri_none, q.paths, hans, rfl⟩,
              rfl, rfl, rfl, rfl, Or.inr rfl, hinv', hlim'.trans hlim1_eq, rfl, rfl⟩
        · -- `kind = 8` but `code ≠ 0` or `cast ≠ .Ours` → discard!
          have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) := by
            rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hkind_op, bind_ok, hcode_op, bind_ok]
            cases hcc : cast with
            | Not => exact absurd hcc hcast_ne
            | Broadcast | Multicast => simp [hk8]
            | Ours =>
              have hcne : code ≠ 0#u8 := fun e => hcond8 ⟨e, hcc⟩
              simp [hk8, hcne]
          have hans : Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths (wire p.val) (castOf link) .discard [] q.paths := by
            refine ⟨fun hia => ⟨d_m, hdm, fun hnoerr => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
            by_cases hc0_u : code = 0#u8
            · have hcast_no : cast ≠ .Ours := fun e => hcond8 ⟨hc0_u, e⟩
              have hc0 : byteAt (payload4 (wire p.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
              have hme : icmp4Meaning d_m.payload = some (.echo 0
                  (BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 4))
                  (BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 6))
                  ((payload4 (wire p.val)).drop 8)) := by
                rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode
                rw [ht8, hc0]; simp [show ¬ (payload4 (wire p.val)).length < 8 by omega]
              have hdm_dst : d_m.header.dst = h.destination.bv := by
                unfold ipv4Meaning at hdm; dsimp only at hdm
                split at hdm
                · split at hdm
                  · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hdst, Nat.mod_eq_of_lt (u32_lt h.destination)])
                  · cases hdm
                · cases hdm
              refine ⟨_, spec_c, hme, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, hme, Or.inr ⟨rfl, Or.inl ?_⟩⟩, rfl, rfl⟩
              rw [hdm_dst]
              cases hcc : cast with
              | Not => exact absurd hcc hcast_ne
              | Ours => exact absurd hcc hcast_no
              | Broadcast =>
                obtain ⟨_, hbi, _⟩ := hbc.mp hcc
                rcases hbi with h1 | h2 | ⟨e, he, hp, hd⟩
                · left; unfold v4IsLimitedBroadcast; simpa using h1
                · right; left; unfold v4IsZeroBroadcast; simpa using h2
                · right; right; left
                  show (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h.destination.val) = true
                  rw [broadcast4_hostOf_iff]; exact ⟨e, he, hp, hd⟩
              | Multicast =>
                obtain ⟨_, hmc_d, _, _, _⟩ := hmc.mp hcc
                right; right; right; unfold v4IsMulticast
                simp only [UScalar.bv_toNat, hmc_d]
            · exfalso
              apply hnoerr .undefinedCode
              rw [hdm_pay]; unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes
              rw [ht8, hbt1]
              refine ⟨by omega, by decide, fun e => hc0_u (UScalar.eq_of_val_eq e)⟩
          refine ⟨.Done, host1, hdeliv_ok, trivial, Or.inl ?_⟩
          refine ⟨.icmp4 t (wire p.val) (castOf link) .none .discard [], q,
            ⟨hp1v, hacc, hri_none, q.paths, hans, by cases q; simp⟩,
            rfl, rfl, rfl, rfl, Or.inr rfl, hinv1, hlim1_eq, rfl, rfl⟩
      · by_cases hk5 : kind = 5#u8
        · have ht5 : byteAt (payload4 (wire p.val)) 0 = 5 := by rw [hbt0, hk5]; rfl
          have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
            rintro ⟨_, q0, pr0, heq4, _, _⟩
            rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
          obtain ⟨h', hred_run, hred_res⟩ :=
            handle_redirect_spec mem c e4 e6 g4 g6 { s with host := host1 } q hinv1
              (wire p.val) hwf hwh hclean hp1v (castOf link) haddr d_m hdm hdm_pay
              h.source hsrc msg hmsg_w h8m hcv ht5 t
          have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, h') := by
            rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hkind_op, bind_ok, hcode_op, bind_ok]
            simp only [hk8, ↓reduceIte]
            simp only [hk5, ↓reduceIte, hred_run, bind_ok]
          rcases hred_res with ⟨hpos, hh'_eq⟩ | ⟨act, st', hans, hinv', hlim', _⟩
          · refine ⟨.Done, h', hdeliv_ok, trivial, Or.inr ⟨rfl, ?_, hp1v, by rw [hh'_eq]; exact hinv1, by rw [hh'_eq]; exact hlim1_eq⟩⟩
            rw [hhost1_eq] at hpos; exact hpos
          · refine ⟨.Done, h', hdeliv_ok, trivial, Or.inl ?_⟩
            refine ⟨.icmp4 t (wire p.val) (castOf link) .none act [], { q with paths := st' },
              ⟨hp1v, hacc, hri_none, st', hans, by cases q; simp⟩,
              rfl, rfl, rfl, rfl, Or.inr rfl, hinv', hlim'.trans hlim1_eq, rfl, rfl⟩
        · by_cases hkerr : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
          · -- ICMPv4 error (types 3, 11, 12) → `v4.quoted`! NEVER bails out on `icmp.len > 0`!
            have htk : byteAt (payload4 (wire p.val)) 0 = 3 ∨
                byteAt (payload4 (wire p.val)) 0 = 11 ∨ byteAt (payload4 (wire p.val)) 0 = 12 := by
              rcases hkerr with e | e | e <;> [left; (right; left); (right; right)] <;> rw [hbt0, e] <;> rfl
            have hcond_f : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = false := by
              rcases hkerr with rfl | rfl | rfl <;> decide
            have heq4_some : errorQuote4 (icmp4Message (payload4 (wire p.val))) = some ((payload4 (wire p.val)).drop 8) := by
              unfold icmp4Message errorQuote4
              rcases htk with h | h | h <;> simp [h]
            obtain ⟨act, hans⟩ := answer4_of_error_kind c e4 e6 g4 g6 t q.paths (wire p.val) (castOf link)
              d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c h8 htk
            obtain ⟨ou, hou, hq_out⟩ := ok_of_spec
              (quoted_spec mem c e4 e6 g4 g6 hinv.cfgOk host1 s4 (by rw [hhost1_eq]; exact hs4)
                (by rw [hhost1_eq]; exact hs4le) (by rw [hhost1_eq]; exact hs4eq) h
                { cast := cast, link := link } p (wire p.val) rfl hwf hhl htl httl hsrc hdst
                h8 hcast_ne haddr hours hbc)
            cases ou with
            | none =>
              have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) := by
                rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hkind_op, bind_ok, hcode_op, bind_ok]
                simp only [hk8, ↓reduceIte, hk5, hcond_f, Bool.false_eq_true, hou, bind_ok]
              have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
                rintro ⟨_, q0, pr0, heq4, hqp0, hup0⟩
                rw [heq4_some, Option.some.injEq] at heq4; subst heq4
                have hpr1 : pr0 = 1 := hq_out pr0 hqp0
                simp [hostOf, RfcFormIpReading.ipHostOf, hpr1] at hup0
              refine ⟨.Done, host1, hdeliv_ok, trivial, Or.inl ?_⟩
              refine ⟨.icmp4 t (wire p.val) (castOf link) .none act [], q,
                ⟨hp1v, hacc, hri_none, q.paths, hans, by cases q; simp⟩,
                rfl, rfl, rfl, rfl, Or.inr rfl, hinv1, hlim1_eq, rfl, rfl⟩
            | some u =>
              obtain ⟨pr, spec_e, te, hqp, hpr_ne1, hsp_e, _, hrup⟩ := hq_out
              have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Up u, host1) := by
                rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hkind_op, bind_ok, hcode_op, bind_ok]
                simp only [hk8, ↓reduceIte, hk5, hcond_f, Bool.false_eq_true, hou, bind_ok]
              have hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := by
                refine ⟨hacc, hp1v, fun _ => ⟨hcv, h8, Or.inl ⟨?_, ?_⟩⟩⟩
                · change icmpError4 (byteAt (payload4 (wire p.val)) 0) = true
                  rcases htk with e | e | e <;> simp [icmpError4, e]
                · change byteAt (payload4 (wire p.val)) 0 ≠ 4; omega
              have hri_err : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)
                  (.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))) :=
                ⟨hia, by simp [hostOf, RfcFormIpReading.ipHostOf, hpr_ne1], (payload4 (wire p.val)).drop 8,
                  heq4_some, hqp, spec_e, hsp_e, rfl⟩
              refine ⟨.Up u, host1, hdeliv_ok, trivial, Or.inl ?_⟩
              refine ⟨.icmp4 t (wire p.val) (castOf link)
                  (.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))) act [], q,
                ⟨hp1v, hacc, hri_err, q.paths, hans, by cases q; simp⟩,
                rfl, rfl, ⟨_, rfl, hrup⟩, rfl, Or.inr rfl, hinv1, hlim1_eq, rfl, rfl⟩
          · -- All other ICMPv4 kinds (`∉ {8, 5, 3, 11, 12}`): quiet!
            have hne3 : kind ≠ 3#u8 := fun e => hkerr (Or.inl e)
            have hne11 : kind ≠ 11#u8 := fun e => hkerr (Or.inr (Or.inl e))
            have hne12 : kind ≠ 12#u8 := fun e => hkerr (Or.inr (Or.inr e))
            have hcond_t : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = true := by
              simp [hne3, hne11, hne12]
            have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcode_op, bind_ok]
              simp only [hk8, ↓reduceIte, hk5, hcond_t]
            have hne3v : byteAt (payload4 (wire p.val)) 0 ≠ 3 := fun e => hne3 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne5v : byteAt (payload4 (wire p.val)) 0 ≠ 5 := fun e => hk5 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne8v : byteAt (payload4 (wire p.val)) 0 ≠ 8 := fun e => hk8 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne11v : byteAt (payload4 (wire p.val)) 0 ≠ 11 := fun e => hne11 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne12v : byteAt (payload4 (wire p.val)) 0 ≠ 12 := fun e => hne12 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
              rintro ⟨_, q0, pr0, heq4, _, _⟩
              rw [errorQuote4_icmp4Message_ne _ hne3v hne11v hne12v] at heq4; cases heq4
            have hans : ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths (wire p.val) (castOf link) act [] q.paths := by
              by_cases hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)
              · by_cases herr : ∃ e, Icmp4HasError d_m.payload e
                · exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun hne => False.elim (let ⟨e, he⟩ := herr; hne e he),
                    fun _ => ⟨rfl, rfl, rfl⟩⟩, fun h => absurd hia h⟩⟩
                · obtain ⟨_, _, hkind⟩ := hia.2.2 none
                  obtain ⟨x, hx⟩ := valid_icmp4_meaning (payload4 (wire p.val)) h8 hkind
                  rw [← hdm_pay] at hx
                  cases hx_case : x with
                  | echo _ _ _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne8v
                  | destinationUnreachable _ _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne3v
                  | timeExceeded _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne11v
                  | parameterProblem _ _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne12v
                  | redirect _ _ _ =>
                    rw [hx_case, hdm_pay] at hx
                    exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne5v
                  | echoReply c0 id0 sq0 data0 =>
                    rw [hx_case] at hx
                    exact ⟨.toIcmpUser (.echoReply c0 id0 sq0 data0), ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | sourceQuench c0 q0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | timestamp c0 id0 sq0 o0 r0 t0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, Or.inr ⟨rfl, Or.inl rfl⟩⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | timestampReply c0 id0 sq0 o0 r0 t0 =>
                    rw [hx_case] at hx
                    exact ⟨.toIcmpUser (.timestampReply c0 id0 sq0 o0 r0 t0), ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | informationRequest c0 id0 sq0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | informationReply c0 id0 sq0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                  | unknown t0 c0 rest0 =>
                    rw [hx_case] at hx
                    exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                      ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                        ⟨hown_c, hdst_c, hx, rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
              · exact ⟨.discard, ⟨fun h => absurd h hia, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
            obtain ⟨act, hans⟩ := hans
            refine ⟨.Done, host1, hdeliv_ok, trivial, Or.inl ?_⟩
            refine ⟨.icmp4 t (wire p.val) (castOf link) .none act [], q,
              ⟨hp1v, hacc, hri_none, q.paths, hans, by cases q; simp⟩,
              rfl, rfl, rfl, rfl, Or.inr rfl, hinv1, hlim1_eq, rfl, rfl⟩
  · -- Non-ICMPv4 transport delivery (`v4.datagram`): NEVER bails out on `icmp.len > 0`!
    have hp1v : v4Protocol (wire p.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; rfl))
    obtain ⟨pkt, hpkt_op, hpkt_eq, _⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
          { «end» := h.total_len } ⦃ sl => sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hpkt_w : wire pkt.val = datagram4 (wire p.val) := by
      rw [hpkt_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
    obtain ⟨dg, hdg, spec_d, ifaces, hsp_d, hif_d, hrdg⟩ :=
      datagram_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq h cast link pkt
        (wire p.val) hwf hwh hp1v hpkt_w hhl htl hsrc hdst hcast_ne haddr hours hbc
    have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p =
        ok (.Up (.Upward (.Transport h.protocol dg)), s.host) := by
      unfold v4.deliver; simp only [hicmp_n, hp1, ↓reduceIte, hpkt_op, bind_ok, hdg]
    refine ⟨.Up (.Upward (.Transport h.protocol dg)), s.host, hdeliv_ok, trivial, Or.inl ?_⟩
    refine ⟨.recv4 (wire p.val) (castOf link) (.transport (v4Protocol (wire p.val))
        (received4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) spec_d ifaces)), q,
      ⟨⟨hacc, rfl, hp1v, by simp [hostOf, RfcFormIpReading.ipHostOf, hp1v], spec_d, ifaces, hsp_d, hif_d, rfl⟩,
        fun h => hp1v h.1, fun h => h.1 hinv.noIpsec, rfl⟩,
      rfl, rfl, ⟨_, rfl, hpr, hrdg⟩, rfl, Or.inl rfl, hinv, rfl, rfl, rfl⟩

/-! ## `v4.refused` refinement (100% unconditional, zero `Refused4Ok`) -/

private theorem datagram4_header_eq (w : List UInt8) (hw : WellFormed4 w) :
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

private theorem mayReport4Bool_elim (a : v4.Cast4) (l : fictionet_interface_packets.LinkCast) (u : U32)
    (h : mayReport4Bool a l u = true) : a = .Ours ∧ l ≠ .Broadcast ∧ u ≠ 0#u32 := by
  unfold mayReport4Bool at h
  cases a <;> cases l <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, bne_iff_ne] at h
  all_goals first | cases h | exact ⟨rfl, (fun e => by cases e), h⟩

/-- Unconditional IPv4 transport refusal refinement (`v4.refused`): refines
`Whole.Step.handBack4` (`HandBack4` with `Icmp4ErrorResponse`), preserving
`IpInv` and leaving `host.limit` / `q.errors6` completely untouched. -/
theorem v4_refused_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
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
  have hnone : ∀ (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb),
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
    let host1 : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with limit4 := lim4' }
    have hinv1 : IpInv mem c e4 e6 g4 g6 { s with host := host1 } q :=
      { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
        pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
        groups4 := hinv.groups4, groups6 := hinv.groups6,
        last4 := hinv.last4, last4Redir := hinv.last4Redir,
        last6 := hinv.last6, reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
        owed := hinv.owed, icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize,
        owedOk := hinv.owedOk, limit := hinv.limit, limit4 := htok4',
        limitNow := hinv.limitNow, paths := hinv.paths,
        sent4Atomic := hinv.sent4Atomic, noIpsec := hinv.noIpsec, defaults := hinv.defaults }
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
      obtain ⟨h', hv4s, _, _, _, _, _, _, _, hlim', _, hnow', _, _, _, _, _, _, _, _, _, _, hsend_res⟩ :=
        v4_send_spec mem c e4 e6 g4 g6 { s with host := host1 } q hinv1 h.destination h.source
          (.V4DestinationUnreachable codeU .Unused) s1
          (.destinationUnreachable codeU.bv none (wire s1.val))
          ⟨by cases why <;> [exact Or.inl rfl; exact Or.inr rfl], rfl⟩ hs1_qok (by
            have : 28 + s1.length ≤ 96 := by omega
            scalar_tac)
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
theorem v4_held_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb)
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
          ((v4Protocol (wire unit.val) ≠ 1 ∧
            ∃ out, Recv4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) out ∧
              (∃ pr d, out = .transport pr d ∧ ReadUp4 u (.upward (.transport pr d)))) ∨
           (v4Protocol (wire unit.val) = 1 ∧
            IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) ∧
            ∃ out, RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) out ∧
              (∃ pr e, out = .error pr e ∧ ReadUp4 u (.upward (.error pr e))) ∧
              ∀ t st, ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t st (wire unit.val) (castOf cast) act [] st))
      | none => True := by
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec unit)
  cases ot with
  | none =>
    exact ⟨none, by unfold v4.held; rw [hot, bind_ok], trivial⟩
  | some h =>
    obtain ⟨hwf, hclean, _, hmean_ex, hhl, htl, _, _, _, _, _, httl, hpr, hsrc, hdst⟩ := htaken
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c e4 e6 g4 g6 hok host s4 hs4 hs4le hs4eq hg4le hg4eq
        (by rw [hcfg]; exact hnoany) h.source h.destination cast)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hok (wire unit.val) hwf.1 h.source h.destination hsrc hdst cast
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, hbc, _⟩ := haddr_iff
    by_cases hac_not : ac = .Not
    · exact ⟨none, by unfold v4.held; rw [hot, bind_ok]; dsimp only; rw [hac, bind_ok]; simp [hac_not], trivial⟩
    have haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) := hne_not.mp hac_not
    have hacc : Accepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) := ⟨hwf, hwh, haddr, hclean⟩
    have hmatch_f := match_cast_not ac hac_not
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
        | Ours | Broadcast | Multicast =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hicmp_n, hp1, bne_self_eq_false, hmsg_op, hcsum_op]
      by_cases hbad : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
      · exact ⟨none, by rw [hstep_icmp, hbad]; simp only [↓reduceIte], trivial⟩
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
          exact ⟨none, by rw [hstep_icmp, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte, hkind_op, bind_ok, hcond_f, hou], trivial⟩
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
            hwf, hclean, haddr, Or.inr ⟨hp1v, hia, _, hri_err, ⟨pr, _, rfl, hrup⟩, fun t st =>
              answer4_of_error_kind c e4 e6 g4 g6 t st (wire unit.val) (castOf cast)
                d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c h8 htk⟩⟩
      · have hcond_t : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = true := by
          have hne3 : kind ≠ 3#u8 := fun e => hkerr (Or.inl e)
          have hne11 : kind ≠ 11#u8 := fun e => hkerr (Or.inr (Or.inl e))
          have hne12 : kind ≠ 12#u8 := fun e => hkerr (Or.inr (Or.inr e))
          simp [hne3, hne11, hne12]
        exact ⟨none, by rw [hstep_icmp, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte, hkind_op, bind_ok, hcond_t], trivial⟩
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
      obtain ⟨dg, hdg, spec_d, ifaces, hsp_d, hif_d, hrdg⟩ :=
        datagram_spec mem c e4 e6 g4 g6 hok host s4 hs4 hs4le hs4eq h ac cast pkt
          (wire unit.val) hwf hwh hp1v hpkt_w hhl htl hsrc hdst hac_not haddr hours hbc
      have hheld_ok : v4.held mem host cast unit = ok (some (.Upward (.Transport h.protocol dg))) := by
        unfold v4.held; rw [hot, bind_ok]; dsimp only; rw [hac, bind_ok]
        have hp1_ne : (h.protocol != 1#u8) = true := bne_iff_ne.mpr hp1
        cases hcc : ac with
        | Not => exact absurd hcc hac_not
        | Ours | Broadcast | Multicast =>
          rw [hcc] at hdg
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hicmp_n, hp1_ne, hpkt_op, hdg]
      refine ⟨some (.Upward (.Transport h.protocol dg)), hheld_ok, hwf, hclean, haddr, Or.inl ⟨hp1v, _, ?_, ?_⟩⟩
      · exact ⟨hacc, rfl, hp1v, by simp [hostOf, RfcFormIpReading.ipHostOf, hp1v], spec_d, ifaces, hsp_d, hif_d, rfl⟩
      · exact ⟨v4Protocol (wire unit.val), _, rfl, hpr, hrdg⟩

/-- Pure ICMPv4 Time Exceeded (code 1) datagram witness for `v4_expirable_of_zero`
(used in `IpInv.reasmV4Ok` for unconditional `Recoverable`). -/
private theorem v4_time_exceeded_witness (src dst : U32) (ttl : U8) (quote : Bytes)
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
      Icmp4Encodes (.timeExceeded 1 quote) out.payload := by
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
        List.cons_append, List.nil_append]
    rw [h1, ← hhd_len, List.drop_left]
    conv_rhs => rw [← List.map_id quote]
    congr 1; funext b; exact UInt8.ofBitVec_toBitVec b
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
        simp only [Nat.reduceSub, Nat.pow_one, UInt8.toBitVec_ofBitVec, UScalar.bv_toNat, Wire.byte_val, UInt8.toBitVec_ofNat, BitVec.toNat_ofNat]
        omega
      · congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp only [Nat.reduceSub, Nat.pow_zero, Nat.div_one, UInt8.toBitVec_ofBitVec, UScalar.bv_toNat, Wire.byte_val, UInt8.toBitVec_ofNat, BitVec.toNat_ofNat]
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
  refine ⟨d, bout, henc, ⟨hfo, hmf⟩, hihl5, htl_eq, htos, hdf, hmf, hfo, httl, hpr,
    BitVec.eq_of_toNat_eq (by rw [hsrc]; change beNat (wire s) 0 4 = src.val; exact hbe_s),
    BitVec.eq_of_toNat_eq (by rw [hdst]; change beNat (wire dd) 0 4 = dst.val; exact hbe_d),
    hblen, hmean_ft, by rw [hpay]; exact hicmp_enc⟩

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
          unfold v4HeaderLen v4Ihl quote byteAt
          simp [List.getElem?_take, show 0 < v4HeaderLen z.invoking + 8 by omega]
          have := htrust.2.2.2.1; unfold v4HeaderLen at hhl20 ⊢; omega
        obtain ⟨out, bout, henc, hwh_o, hihl_o, htl_o, htos_o, hdf_o, hmf_o, hfo_o, httl_o, hpr_o, hsrc_o, hdst_o, hblen, hmean_o, hx_o⟩ :=
          v4_time_exceeded_witness e_src.address src c.hop_limit quote hq_len hq_v4 hq_ihl hq_hl
        let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, bout, 0⟩
        have hfh_all : ∀ st', PathsInv c redir st' →
            FirstHop (hostOf c e4 e6 g4 g6) st' (Whole.key4 bout) f.nextHop ∧
            ∃ st'', CacheAfterSend (hostOf c e4 e6 g4 g6) st' (Whole.key4 bout) f.nextHop st'' ∧ PathsInv c redir st'' := by
          intro st' hp'
          have hk_b : Whole.key4 bout = ⟨false, natBytes 4 e_src.address.val, natBytes 4 src.val, 0⟩ := by
            have hsrc_b : source4 bout = natBytes 4 e_src.address.val := by
              have := ipv4Meaning_bytes_eq bout out hmean_o; rw [this.1, hsrc_o]; rfl
            have hdst_b : destination4 bout = natBytes 4 src.val := by
              have := ipv4Meaning_bytes_eq bout out hmean_o; rw [this.2.1, hdst_o]; rfl
            have htos_b : v4Tos bout = 0 := by
              have := ipv4Meaning_bytes_eq bout out hmean_o; rw [this.2.2, htos_o]
            unfold Whole.key4; rw [hsrc_b, hdst_b, htos_b]
          rw [hk_b]
          have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 redir st' hp' e_src.address src 0#u8
          rw [hhop] at hfh; exact hfh
        have hnot6 : decide (bout.length ≥ 40 ∧ byteAt bout 0 / 16 = 6) = false := by
          have hv4 : byteAt bout 0 / 16 = 4 := (ipv4Meaning_some_wf bout out hmean_o).2.1
          simp [hv4]
        have hok_f : OwedFrameOk c e4 e6 g4 g6 redir f := by
          unfold OwedFrameOk; simp only [f, hnot6]
          exact ⟨by omega, rfl, fun _ => ⟨out, hmean_o, hdf_o, hmf_o, hfo_o⟩, hfh_all⟩
        obtain ⟨hnb_s, hlt14_s, hne0_s, hne127_s⟩ := local4_facts c e4 e6 g4 g6 hok e_src.address hloc_s
        have hsrc_ok : ¬ v4IsThisNetwork src.bv ∧ ¬ v4IsLoopback src.bv := by
          constructor
          · intro h0; apply hsupp; unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
            right; right; right; right; right; right; right; left; rw [hsrc_bv]; exact h0
          · intro h127; apply hsupp; unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
            right; right; right; right; right; right; right; right; left; rw [hsrc_bv]; exact h127
        have hown_src : (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress out.header.src := by
          rw [hsrc_o]; show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 e_src.address.val) = true
          rw [local4_hostOf_iff]; exact hloc_s
        have hmay_send : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out := by
          refine ⟨by rw [httl_o]; exact hok.2.2.1,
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
          rw [sendLimit_hostOf]; simp only [hostOf, RfcFormIpReading.ipHostOf, min_self]
          omega
        exact Or.inr ⟨[f], z, out, .timeExceeded 1 quote, by simp, fun f' hf' => by simp at hf'; subst hf'; exact hok_f,
          hz, hab, hcar, herr_resp⟩
      · -- No `e ∈ e4` has `hop4For c e4 redir e.address src 0 = some nh` → NO `FirstHop` for ANY `out`!
        refine Or.inl (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr fun out x herr => ?_)⟩))
        have hown : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 out.header.src.toNat) = true := herr.2.2.2.2.1
        have hsrc_u : U32 := UScalar.ofNat out.header.src.toNat (by have := out.header.src.isLt; change out.header.src.toNat ≤ 4294967295; omega)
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
