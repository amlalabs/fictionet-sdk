import DatagramsInterface.Effect.ErroredCoherence
import IpLayer.Effect.V4.SourceAllowedByPrefix4
import Ipv4Decode
import IpLayer.Effect.V4.SourceRouted
import IpLayer.Effect.V4.TakenIngress
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Lemmas.SpecFields.WireSpec
import IpLayer.Lemmas.SpecFields.Ipv4Codec
import IpLayer.Lemmas.SpecFields.Ipv4Decode

/-! # IP layer proofs: V4 Base

This file: `castOf`, `specOf`, `ReadDatagram4`, `ReadError4`, `slice_idx_ok`, `ReadUp4`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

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
  | .Acquiring => none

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
  r.sourceAnycast = d.source_anycast ∧
  (∃ source destination, d.endpoints = .V4 source destination) ∧
  (d.specific ≠ .Acquiring → d.endpoints.delivery d.link d.directed_broadcast = ok d.delivery) ∧
  RfcFormIpReading.ipDatagramWire d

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
  r.message = .v4 (icmp4Message bytes) ∧
  RfcFormIpReading.ipCoherentError e ∧
  RfcFormIpReading.ipErroredWire e

theorem slice_idx_ok (s : Slice U8) (k : Usize) (n : Nat) (hkn : k.val = n) (hk : n < s.length) :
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
      · simp [h136, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
      · by_cases h148 : t = 148
        · simp [h148, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
        · by_cases h68 : t = 68
          · simp [h68, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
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
                · simp [h7,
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

theorem ipv4Meaning_sending_eq_recv_no_opts (b : Bytes) (hhl : v4HeaderLen b = 20) :
    ipv4Meaning b true true = ipv4Meaning b false true := by
  unfold ipv4Meaning
  rw [hhl]
  have hf : (frameIpv4Options 20 (slice b 20 (20 - 20))).items = [] := by
    simp only [Nat.sub_self, slice, List.take_zero]
    rw [frameIpv4Options]
  simp only [hf, interpretAll]

theorem options_fault_none_iff (w : List UInt8) :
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

/-- What `v4.taken p` gives when it accepts `p` with header `h`, by name. -/
structure TakenPost (p : Slice U8) (h : fictionet_proto_ip.ipv4.Header) : Prop where
  well_formed : WellFormed4 (wire p.val)
  clean : Clean4 (wire p.val)
  trusted : V4HeaderTrusted (wire p.val)
  meaning : (∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val))
  header_len_eq : h.header_len.val = v4HeaderLen (wire p.val)
  total_len_eq : h.total_len.val = v4TotalLength (wire p.val)
  tos_eq : h.tos.val = v4Tos (wire p.val)
  identification_eq : h.identification.val = v4Identification (wire p.val)
  dont_fragment_eq : h.dont_fragment = v4DF (wire p.val)
  more_fragments_eq : h.more_fragments = v4MF (wire p.val)
  fragment_offset_eq : h.fragment_offset.val = v4FragmentOffset (wire p.val)
  ttl_eq : h.ttl.val = v4Ttl (wire p.val)
  protocol_eq : h.protocol.val = v4Protocol (wire p.val)
  source_eq : h.source.val = v4Src (wire p.val)
  destination_eq : h.destination.val = v4Dst (wire p.val)

/-- The decoder reads a validated IPv4 header for an internally stored datagram. -/
theorem taken_spec (p : Slice U8) :
    v4.taken p ⦃ r =>
      match r with
      | none => ¬ (WellFormed4 (wire p.val) ∧ Clean4 (wire p.val))
      | some h => TakenPost p h ⦄ := by
  unfold v4.taken
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  have hmin : fictionet_proto_ip.ipv4.HEADER_MIN = 20#usize := by
    unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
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
        simp only [h20', ↓reduceIte, hw0, hi1, lift, bind_ok]
      exact hlhs.trans hrhs.symm
  rw [hdec_step]
  by_cases h20 : Slice.len p < 20#usize
  · simp only [h20, ↓reduceIte, bind_ok, WP.spec_ok]
    intro ⟨hw, _⟩; have := hw.fields.len_ge_20; rw [hlen] at this; scalar_tac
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
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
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
      have h4 : ver = 4#u8 := UScalar.eq_of_val_eq (by rw [hverv, hw.fields.version_4]; rfl)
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
      intro ⟨hw, _⟩; have := hw.fields.ihl_ge_5; unfold v4HeaderLen at hhlv; scalar_tac
    simp only [hbad_ihl, ↓reduceIte]
    have hhl20 : 20 ≤ hl.val := by scalar_tac
    have hihl5 : 5 ≤ v4Ihl (wire p.val) := by unfold v4HeaderLen at hhlv; omega
    by_cases htrunc_hl : Slice.len p < hl
    · simp only [htrunc_hl, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have := hw.fields.header_le_total; have := hw.fields.total_le_len
      rw [hlen] at this; unfold v4HeaderLen at hhlv; scalar_tac
    simp only [htrunc_hl, ↓reduceIte]
    have hpl_hl : hl.val ≤ p.length := by scalar_tac
    step as ⟨hdr, hhdr⟩
    have hhdrlen : hdr.length = hl.val := by
      simp [Slice.length, hhdr, List.slice, show hl.val ≤ p.val.length from by simpa [Slice.length] using hpl_hl]
    have hhdr_w : wire hdr.val = header4 (wire p.val) := by
      rw [hhdr, wire_eq]
      unfold header4
      simp only [List.slice, wire, List.drop_zero, List.map_take, hhlv, v4HeaderLen, Nat.sub_zero]
    obtain ⟨ck, hck, hck_spec⟩ := ok_of_spec (IpCodecWire.checksum_verifies hdr)
    rw [hck, bind_ok]
    by_cases hbad_ck : ck != 0#u16
    · simp only [hbad_ck, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have hck0 : ck = 0#u16 := UScalar.eq_of_val_eq (by
        have := hck_spec.mpr (by change ChecksumVerifies (wire hdr.val); rw [hhdr_w]; exact hw.fields.checksum_ok)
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
      have := hw.fields.header_le_total; unfold v4HeaderLen at hhlv; scalar_tac
    simp only [hbad_tl, ↓reduceIte]
    have hhl_le_tl : v4Ihl (wire p.val) * 4 ≤ v4TotalLength (wire p.val) := by
      unfold v4HeaderLen at hhlv; scalar_tac
    by_cases htrunc_tl : Slice.len p < tl
    · simp only [htrunc_tl, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have := hw.fields.total_le_len; rw [hlen] at this; scalar_tac
    simp only [htrunc_tl, ↓reduceIte]
    have htl_le_p : v4TotalLength (wire p.val) ≤ (wire p.val).length := by
      rw [hlen]; scalar_tac
    have hwf : WellFormed4 (wire p.val) := WellFormed4Fields.spec {
      len_ge_20 := by rw [hlen]; exact hp20
      version_4 := hv4eq
      ihl_ge_5 := hihl5
      header_le_total := hhl_le_tl
      total_le_len := htl_le_p
      checksum_ok := hck_ok }
    obtain ⟨optok, hoptok, hopt_iff⟩ := ok_of_spec (options_ok_deliver_spec p hl hhl20 hhl60 hpl_hl)
    rw [hoptok, bind_ok]
    rw [hhlv] at hopt_iff
    by_cases hopt : optok = true
    · simp only [hopt, ↓reduceIte]
      have hclean : Clean4 (wire p.val) := (options_fault_none_iff (wire p.val)).mpr (hopt_iff.mp hopt)
      obtain ⟨h, hh, hread⟩ := Ipv4Decode.fields_read p hl tl hp20
      rw [hh, bind_ok, bind_ok, WP.spec_ok]
      have htrust : V4HeaderTrusted (wire p.val) := V4HeaderTrustedFields.spec {
        len_ge_20 := hwf.fields.len_ge_20
        version_4 := hwf.fields.version_4
        ihl_ge_5 := hwf.fields.ihl_ge_5
        len_ge_header := by rw [← hhlv]; omega
        checksum_ok := hck_ok }
      have hmean : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val) := by
        obtain ⟨herr, hall⟩ := hopt_iff.mp hopt
        have hhi : ∃ os, interpretAll (frameIpv4Options 20 (slice (wire p.val) 20 (v4HeaderLen (wire p.val) - 20))).items = .ok os := by
          exact (Ipv4Decode.interpret_iff _).mpr (fun pos o hmem => (hall pos o hmem).1)
        obtain ⟨os, hos⟩ := hhi
        unfold ipv4Meaning
        have hlen20 : (wire p.val).length ≥ 20 := hwf.fields.len_ge_20
        have hihl : v4Ihl (wire p.val) ≥ 5 := hwf.fields.ihl_ge_5
        have hhdr : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.fields.header_le_total
        have htot : v4TotalLength (wire p.val) ≤ (wire p.val).length := hwf.fields.total_le_len
        simp only [hlen20, hihl, hhdr, htot, herr, and_self, ↓reduceIte, hos]
        refine ⟨_, rfl, ?_⟩
        rfl
      have hf := hread.fields.fields
      exact {
        well_formed := hwf
        clean := hclean
        trusted := htrust
        meaning := hmean
        header_len_eq := by rw [hread.header_len_eq, hhlv]
        total_len_eq := by rw [hread.total_len_eq, htlv]
        tos_eq := hf.tos_eq
        identification_eq := hf.identification_eq
        dont_fragment_eq := hf.dont_fragment_eq
        more_fragments_eq := hf.more_fragments_eq
        fragment_offset_eq := hf.fragment_offset_eq
        ttl_eq := hf.ttl_eq
        protocol_eq := hf.protocol_eq
        source_eq := hf.source_eq
        destination_eq := hf.destination_eq }
    · simp only [hopt, Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨_, hclean⟩
      exact hopt (hopt_iff.mpr ((options_fault_none_iff (wire p.val)).mp hclean))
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
      have hdec := Ipv4Decode.header_decode_ok hr
      have htrust : V4HeaderTrusted (wire p.val) := hdec.trusted
      obtain ⟨d, hmd, hdp⟩ := hdec.meaning
      have hwf : WellFormed4 (wire p.val) := WellFormed4Fields.spec {
        len_ge_20 := htrust.fields.len_ge_20
        version_4 := htrust.fields.version_4
        ihl_ge_5 := htrust.fields.ihl_ge_5
        header_le_total := hdec.header_le_total
        total_le_len := hdec.total_le_len
        checksum_ok := htrust.fields.checksum_ok }
      have hclean : Clean4 (wire p.val) :=
        (options_fault_none_iff (wire p.val)).mpr ⟨by rw [hframe_empty], fun _ _ hm => by rw [hframe_empty] at hm; cases hm⟩
      have hdp' : d.payload = payload4 (wire p.val) := by
        rw [hdp, hdec.header_len_eq, hdec.total_len_eq]; rfl
      exact {
        well_formed := hwf
        clean := hclean
        trusted := htrust
        meaning := ⟨d, hmd, hdp'⟩
        header_len_eq := hdec.header_len_eq
        total_len_eq := hdec.total_len_eq
        tos_eq := hdec.tos_eq
        identification_eq := hdec.identification_eq
        dont_fragment_eq := hdec.dont_fragment_eq
        more_fragments_eq := hdec.more_fragments_eq
        fragment_offset_eq := hdec.fragment_offset_eq
        ttl_eq := hdec.ttl_eq
        protocol_eq := hdec.protocol_eq
        source_eq := hdec.source_eq
        destination_eq := hdec.destination_eq }
    | Err e =>
      simp only [WP.spec_ok]
      intro ⟨hwf, _⟩
      obtain ⟨_, herr⟩ := hspec
      cases e with
      | Truncated =>
        change Ipv4HasError (wire p.val) .truncated at herr
        unfold Ipv4HasError at herr
        rcases herr with h1 | ⟨_, h2⟩ | ⟨_, h3⟩
        · have := hwf.fields.len_ge_20; omega
        · have := hwf.fields.header_le_total; have := hwf.fields.total_le_len; unfold v4HeaderLen at *; omega
        · have := hwf.fields.total_le_len; omega
      | BadVersion =>
        change Ipv4HasError (wire p.val) .badVersion at herr
        exact herr.2 hwf.fields.version_4
      | BadIhl =>
        change Ipv4HasError (wire p.val) .badIhl at herr
        have := herr.2; have := hwf.fields.ihl_ge_5; omega
      | BadChecksum =>
        change Ipv4HasError (wire p.val) .badChecksum at herr
        have hck_w : ChecksumVerifies ((wire p.val).take (v4HeaderLen (wire p.val))) := hwf.fields.checksum_ok
        exact herr.2.2.2 hck_w
      | BadTotalLength =>
        change Ipv4HasError (wire p.val) .badTotalLength at herr
        have := herr.2; have := hwf.fields.header_le_total; unfold v4HeaderLen at *; omega
      | Option =>
        obtain ⟨q, hq⟩ := herr
        rcases hq with h | h | h | h | h <;>
          (change Ipv4HasError (wire p.val) _ at h; dsimp only [Ipv4HasError, Ipv4OptionsError] at h; rw [hframe_empty] at h; simp at h)

/-- The IPv4 host reads valid headers that carry no source route. -/
theorem taken_ingress_spec (p : Slice U8) :
    v4.taken_ingress p ⦃ r =>
      match r with
      | none => ¬ (WellFormed4 (wire p.val) ∧ Clean4 (wire p.val) ∧
          (options4 (wire p.val)).any sourceRoute = false)
      | some h => TakenPost p h ∧ (options4 (wire p.val)).any sourceRoute = false ⦄ := by
  obtain ⟨parsed, run, spec⟩ := ok_of_spec (taken_spec p)
  cases parsed with
  | none =>
    rw [(IpEffect.taken_ingress_effect p none).mpr (.invalid run), WP.spec_ok]
    intro accept
    exact spec ⟨accept.left, accept.right.left⟩
  | some h =>
    have routeRun := IpEffect.source_routed_eq h p spec.well_formed spec.header_len_eq
    cases routed : (options4 (wire p.val)).any sourceRoute with
    | false =>
      rw [routed] at routeRun
      rw [(IpEffect.taken_ingress_effect p (some h)).mpr (.accepted run routeRun), WP.spec_ok]
      exact ⟨spec, rfl⟩
    | true =>
      rw [routed] at routeRun
      rw [(IpEffect.taken_ingress_effect p none).mpr (.blocked run routeRun), WP.spec_ok]
      simp

/-- Successful ingress supplies the route decision required by the native profile. -/
theorem taken_source_route_allowed {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header}
    (run : v4.taken_ingress p = ok (some h)) : SourceRouteAllowed4 ipChoices (wire p.val) := by
  have accepted := taken_ingress_spec p
  rw [run, WP.spec_ok] at accepted
  exact accepted.right

/-! ## `v4.Host.addressed4` against `Addressed4 (hostOf c e4 e6)` -/

/-- This prefix rejects its directed broadcast or its address on an ordinary link. -/
def PrefixRejects4 (loopback : Bool) (source : U32) (entry : Cidr4) : Prop :=
  (entry.«prefix».val < 31 ∧ (directed entry).toNat = source.val) ∨
    (loopback = false ∧ entry.address.val = source.val)

/-- The source is bad for IPv4 arrival against `e4`. -/
def SrcBad4 (e4 : List Cidr4) (loopback : Bool) (s d : U32) : Prop :=
  14 ≤ s.val / 268435456 ∨ s.val / 16777216 = 127 ∨ d.val / 16777216 = 127 ∨
    ∃ e ∈ e4, PrefixRejects4 loopback s e

/-- The destination is one of `e4`'s addresses. -/
def IsLocal4 (e4 : List Cidr4) (d : U32) : Prop :=
  ∃ e ∈ e4, e.address.val = d.val

/-- The destination is a broadcast `e4` takes. -/
def IsBcast4 (e4 : List Cidr4) (d : U32) : Prop :=
  d.val = 4294967295 ∨ d.val = 0 ∨ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = d.val

theorem broadcast_of_spec (e : Cidr4) :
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

theorem source_allowed_by_prefix4_spec (entry : Cidr4) (source : U32) (loopback : Bool) :
    v4.source_allowed_by_prefix4 entry source loopback ⦃ answer =>
      answer = if PrefixRejects4 loopback source entry then false else true ⦄ := by
  obtain ⟨broadcast, read, facts⟩ := ok_of_spec (broadcast_of_spec entry)
  rw [IpEffect.source_allowed_by_prefix4_eq entry source loopback broadcast read, WP.spec_ok]
  have isBroadcast : broadcast = some source ↔
      entry.«prefix».val < 31 ∧ (directed entry).toNat = source.val := by
    cases broadcast with
    | none => simp [facts]
    | some address =>
      obtain ⟨small, bits⟩ := facts
      simp only [Option.some.injEq, small, true_and]
      constructor
      · rintro rfl
        rw [← bits, UScalar.bv_toNat]
      · intro values
        apply UScalar.eq_of_val_eq
        rw [← bits, UScalar.bv_toNat] at values
        exact values
  by_cases bc : entry.«prefix».val < 31 ∧ (directed entry).toNat = source.val
  · simp [PrefixRejects4, bc, isBroadcast.mpr bc]
  · have differentBroadcast := mt isBroadcast.mp bc
    have equal : entry.address.val = source.val ↔ entry.address = source :=
      ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
    cases loopback <;> by_cases own : entry.address = source <;>
      simp [PrefixRejects4, bc, differentBroadcast, equal, own]

noncomputable def acquisitionRejects4 (loopback : Bool) (s d : U32) (e : Cidr4) : Bool :=
  decide (PrefixRejects4 loopback s e ∨ (e.«prefix».val < 31 ∧ (directed e).toNat = d.val))

theorem acquisitionRejects4_true (loopback : Bool) (s d : U32) (e : Cidr4) :
    acquisitionRejects4 loopback s d e = true ↔
      PrefixRejects4 loopback s e ∨ (e.«prefix».val < 31 ∧ (directed e).toNat = d.val) := by
  unfold acquisitionRejects4
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- The acquisition scan validates the source and excludes directed broadcast destinations. -/
theorem acquired4_loop_spec (c : Config) (len : Usize) (src dst : U32) (addresses : Slice Cidr4)
    (fits : len.val ≤ addresses.length) :
    ∀ (fuel : Nat) (i : Usize), len.val - i.val ≤ fuel →
      v4.Host.acquired4_loop c len src dst addresses i ⦃ b =>
        b = !(((addresses.val.take len.val).drop i.val).any (acquisitionRejects4 c.loopback src dst)) ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro i left
    rw [v4.Host.acquired4_loop]
    have past : ¬ i < len := by scalar_tac
    have empty : (addresses.val.take len.val).drop i.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]
      omega
    simp [past, empty, WP.spec_ok]
  | succ fuel ih =>
    intro i left
    rw [v4.Host.acquired4_loop]
    by_cases live : i < len
    · simp only [live, ↓reduceIte]
      have iFits : i.val < addresses.length := by scalar_tac
      have iTake : i.val < (addresses.val.take len.val).length := by
        rw [List.length_take]; unfold Slice.length at fits; scalar_tac
      have take : (addresses.val.take len.val).drop i.val =
          addresses.val[i.val] :: (addresses.val.take len.val).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons iTake, List.getElem_take]
      step with Slice.index_usize_spec addresses i iFits as ⟨entry, read⟩
      obtain ⟨allowed, runAllowed, resultAllowed⟩ :=
        ok_of_spec (source_allowed_by_prefix4_spec entry src c.loopback)
      rw [runAllowed, bind_ok, resultAllowed]
      by_cases rejected : PrefixRejects4 c.loopback src entry
      · simp [rejected, acquisitionRejects4, take, ← read, WP.spec_ok]
      · simp only [rejected, ↓reduceIte]
        step with broadcast_of_spec entry as ⟨broadcast, shape⟩
        have step_next (skip : acquisitionRejects4 c.loopback src dst entry = false) :
            (do
              let next ← i + 1#usize
              v4.Host.acquired4_loop c len src dst addresses next) ⦃ b =>
                b = !(((addresses.val.take len.val).drop i.val).any (acquisitionRejects4 c.loopback src dst)) ⦄ := by
          simp only [take, List.any_cons, ← read, skip, Bool.false_or]
          step as ⟨next, nextVal⟩
          rw [← nextVal]
          exact ih next (by omega)
        cases broadcast with
        | none =>
          exact step_next (by simp [acquisitionRejects4, rejected, shape])
        | some broadcastAddress =>
          obtain ⟨narrow, value⟩ := shape
          have matchesDst : broadcastAddress = dst ↔ (directed entry).toNat = dst.val := by
            rw [← value]
            exact ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
          by_cases conflict : broadcastAddress = dst
          · simp [conflict, acquisitionRejects4, rejected, narrow, matchesDst.mp conflict, take, ← read, WP.spec_ok]
          · simp only [conflict, ↓reduceIte]
            exact step_next (by simp [acquisitionRejects4, rejected, narrow, mt matchesDst.mpr conflict])
    · have empty : (addresses.val.take len.val).drop i.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]
        have : ¬ i.val < len.val := live
        omega
      simp [live, empty, WP.spec_ok]

theorem unicast4_native (dst : U32) :
    routes.is_unicast4 dst = ok (decide
      (dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14)) := by
  unfold routes.is_unicast4
  obtain ⟨s, run, val, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := dst) (y := 24#i32) (by decide) (by decide))
  obtain ⟨t, run', val', _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := dst) (y := 28#i32) (by decide) (by decide))
  rw [Nat.shiftRight_eq_div_pow] at val val'
  rw [run, bind_ok, run', bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have h0 : s = 0#u32 ↔ s.val = 0 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  have h127 : s = 127#u32 ↔ s.val = 127 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  simp only [Ne, h0, h127]
  change (s.val ≠ 0 ∧ s.val ≠ 127) ∧ t.val < 14 ↔ _
  rw [val, val', and_assoc]
  rfl

def classify4F (cast : v4.Cast4) (e : Cidr4) (d : U32) : v4.Cast4 :=
  match cast with
  | .Not =>
      if e.address = d then .Ours
      else if e.«prefix».val < 31 ∧ directed e = d.bv then .Broadcast
      else .Not
  | c => c

theorem classify4_spec (cast : v4.Cast4) (e : Cidr4) (d : U32) :
    v4.classify4 cast e d ⦃ r => r = classify4F cast e d ⦄ := by
  unfold v4.classify4
  cases cast with
  | Ours | Broadcast | Multicast | Acquiring => simp [classify4F]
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

def final4F (g4 : List U32) (d : U32) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) : v4.Cast4 :=
  match cast, link with
  | .Ours, .Broadcast => .Not
  | .Not, _ => if d.val / 268435456 = 14 ∧ d ∈ g4 then .Multicast else .Not
  | c, _ => c

theorem directed_not_mcast (e : Cidr4) (h224 : e.address.val / 16777216 < 224)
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

end IpLayerV4
