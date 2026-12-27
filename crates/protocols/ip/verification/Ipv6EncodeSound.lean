import Ipv6EncodeFacts
import Ipv6EncodeConverses
import Ipv6Write

/-! # Every packet `ipv6::valid` takes is an RFC 8200 encoding

`encodes_of_sendable`: a packet made of a fixed header (version 6, its
Payload Length field `fieldOf` its payload), the chain `chainOctets hs` of
headers named in turn, each with a layout, and the octets `body` after them,
that `Sendable` describes (what `ipv6::valid` decides), is an encoding
(`Ipv6Encodes`) for the node `cfg` of the packet `rfc/ip` reads from it, with
the headers `hs` describe and `body` after them. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6EncodeSound

open Ipv6EncodeDefs Ipv6EncodeWalk Ipv6EncodeSend Ipv6EncodeFacts Ipv6EncodeConverses

/-! ## What the walk of `ipv6::headers_valid` carries -/

/-- A Jumbo Payload option, a Router Alert for RSVP, or a Fragment header seen
over a chain came from its headers: the jumbo and the alert from Hop-by-Hop
Options, its first header. -/
theorem hdrs_flags (cfg : Ipv6Config) (field payload : Nat) (body : Bytes) :
    ∀ (hs : List (ip.Extension × Bytes)) (pos : Nat) (first : Bool) (s0 s : ipv6.Seen),
      hdrsSeen cfg field payload body pos first s0 hs = some s →
      ((s.jumbo = true → s0.jumbo = true ∨ ∃ nh' sp d rest, hs = (.HopByHop nh' sp, d) :: rest ∧
        first = true ∧ ∃ L, firstJumbo (walkOptions cfg true pos field (pos + 2) d).options = some L ∧
          L.toNat = payload) ∧
      (s.rsvp = true → s0.rsvp = true ∨ ∃ nh' sp d rest, hs = (.HopByHop nh' sp, d) :: rest ∧
        first = true ∧
        Ipv6Option.routerAlert (BitVec.ofNat 16 1) ∈ (walkOptions cfg true pos field (pos + 2) d).options) ∧
      (s.fragment = false → s0.fragment = false ∧ ∀ x ∈ hs, kindOf x.1 ≠ 44)) ∧
      ((s0.fragment_data = true → s0.fragment = true) → s.fragment_data = true → s.fragment = true) := by
  intro hs
  induction hs with
  | nil =>
    intro pos first s0 s h
    simp only [hdrsSeen, Option.some.injEq] at h
    subst h
    refine ⟨⟨fun hj => Or.inl hj, fun hr => Or.inl hr, fun hf => ⟨hf, by simp⟩⟩, fun h => h⟩
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    intro pos first s0 s hseen
    simp only [hdrsSeen] at hseen
    cases hh : hdrSeen cfg field payload pos first rest.isEmpty h d body s0 with
    | none => rw [hh] at hseen; cases hseen
    | some s' =>
      rw [hh] at hseen
      simp only at hseen
      obtain ⟨⟨ihj, ihr, ihf⟩, ihd⟩ := ih _ false s' s hseen
      cases h with
      | HopByHop nh' sp =>
        simp only [hdrSeen] at hh
        split at hh
        · rename_i hc
          obtain ⟨hfirst, -, -, hos⟩ := hc
          simp only [Option.some.injEq] at hh
          subst hh
          refine ⟨⟨fun hj => ?_, fun hr => ?_, fun hf => ?_⟩, fun hd0 hd => ?_⟩
          · rcases ihj hj with hj' | ⟨_, _, _, _, _, hf, _⟩
            · rcases seenAfter_jumbo s0 _ hj' with h0 | ⟨L, hL⟩
              · exact Or.inl h0
              · exact Or.inr ⟨nh', sp, d, rest, rfl, hfirst, L, hL, optsSendable_jumbo _ _ _ hos L hL⟩
            · cases hf
          · rcases ihr hr with hr' | ⟨_, _, _, _, _, hf, _⟩
            · rcases seenAfter_rsvp s0 _ hr' with h0 | hm
              · exact Or.inl h0
              · exact Or.inr ⟨nh', sp, d, rest, rfl, hfirst, hm⟩
            · cases hf
          · obtain ⟨hf0, hk⟩ := ihf hf
            rw [(seenAfter_fragment_data _ _).2] at hf0
            refine ⟨hf0, ?_⟩
            intro y hy
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · simp [kindOf]
            · exact hk y hy
          · apply ihd _ hd
            rw [(seenAfter_fragment_data _ _).1, (seenAfter_fragment_data _ _).2]; exact hd0
        · cases hh
      | DestinationOptions nh' sp =>
        simp only [hdrSeen] at hh
        split at hh
        · rename_i hc
          obtain ⟨-, -, hos⟩ := hc
          simp only [Option.some.injEq] at hh
          subst hh
          -- Destination Options hold no Router Alert and no Jumbo Payload option
          have hnoj : ∀ (t : ipv6.Seen), (seenAfter t (walkOptions cfg false pos field (pos + 2) d).options).jumbo = t.jumbo ∧
              (seenAfter t (walkOptions cfg false pos field (pos + 2) d).options).rsvp = t.rsvp := by
            intro t
            have hd := walkOptions_dest cfg pos field (pos + 2) d
            generalize (walkOptions cfg false pos field (pos + 2) d).options = os at hd
            induction os generalizing t with
            | nil => simp [seenAfter]
            | cons o os ih' =>
              have h1 := hd o (by simp)
              have h2 : ∀ o' ∈ os, (∀ v, o' ≠ .routerAlert v) ∧ (∀ l, o' ≠ .jumboPayload l) :=
                fun o' ho' => hd o' (by simp [ho'])
              cases o with
              | routerAlert v => exact absurd rfl (h1.1 v)
              | jumboPayload l => exact absurd rfl (h1.2 l)
              | pad1 => simp only [seenAfter]; exact ih' t h2
              | padN _ => simp only [seenAfter]; exact ih' t h2
              | other _ _ => simp only [seenAfter]; exact ih' t h2
          refine ⟨⟨fun hj => ?_, fun hr => ?_, fun hf => ?_⟩, fun hd0 hd => ?_⟩
          · rcases ihj hj with hj' | ⟨_, _, _, _, _, hf, _⟩
            · exact Or.inl (by rw [← (hnoj s0).1]; exact hj')
            · cases hf
          · rcases ihr hr with hr' | ⟨_, _, _, _, _, hf, _⟩
            · exact Or.inl (by rw [← (hnoj s0).2]; exact hr')
            · cases hf
          · obtain ⟨hf0, hk⟩ := ihf hf
            rw [(seenAfter_fragment_data _ _).2] at hf0
            refine ⟨hf0, ?_⟩
            intro y hy
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · simp [kindOf]
            · exact hk y hy
          · apply ihd _ hd
            rw [(seenAfter_fragment_data _ _).1, (seenAfter_fragment_data _ _).2]; exact hd0
        · cases hh
      | Routing nh' rt sl sp =>
        simp only [hdrSeen] at hh
        split at hh
        · simp only [Option.some.injEq] at hh
          subst hh
          refine ⟨⟨fun hj => ?_, fun hr => ?_, fun hf => ?_⟩, fun hd0 hd => ihd hd0 hd⟩
          · rcases ihj hj with hj' | ⟨_, _, _, _, _, hf, _⟩
            · exact Or.inl hj'
            · cases hf
          · rcases ihr hr with hr' | ⟨_, _, _, _, _, hf, _⟩
            · exact Or.inl hr'
            · cases hf
          · obtain ⟨hf0, hk⟩ := ihf hf
            refine ⟨hf0, ?_⟩
            intro y hy
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · simp [kindOf]
            · exact hk y hy
        · cases hh
      | Fragment nh' o m i =>
        simp only [hdrSeen] at hh
        split at hh
        · simp only [Option.some.injEq] at hh
          subst hh
          refine ⟨⟨fun hj => ?_, fun hr => ?_, fun hf => ?_⟩, fun _ hd => ihd (fun _ => rfl) hd⟩
          · rcases ihj hj with hj' | ⟨_, _, _, _, _, hf, _⟩
            · exact Or.inl hj'
            · cases hf
          · rcases ihr hr with hr' | ⟨_, _, _, _, _, hf, _⟩
            · exact Or.inl hr'
            · cases hf
          · obtain ⟨hf0, -⟩ := ihf hf
            simp at hf0
        · cases hh
      | Authentication _ _ _ _ => simp [hdrSeen] at hh

/-- What `Ipv6Encodes` asks of each extension header's options. -/
def ExtRule (e : Ipv6ExtEntry) : Prop :=
  match e.ext with
  | .hopByHop opts =>
    (opts.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤ 1 ∧
    (opts.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length ≤ 1
  | .destination opts => ∀ o ∈ opts, match o with
    | .other 5 _ => False
    | .routerAlert _ | .jumboPayload _ => False
    | _ => True
  | _ => True

theorem dest_rule (payload : Nat) (s : ipv6.Seen) (cfg : Ipv6Config) (hs base pos : Nat) (d : Bytes)
    (h : OptsSendable payload s (walkOptions cfg false hs base pos d).options) :
    ∀ o ∈ (walkOptions cfg false hs base pos d).options, match o with
      | .other 5 _ => False
      | .routerAlert _ | .jumboPayload _ => False
      | _ => True := by
  intro o ho
  have h5 := optsSendable_no_type5 _ _ _ h
  have hd := walkOptions_dest cfg hs base pos d o ho
  cases o with
  | routerAlert v => exact hd.1 v rfl
  | jumboPayload l => exact hd.2 l rfl
  | pad1 => trivial
  | padN _ => trivial
  | other t x =>
    by_cases ht : t = 5
    · subst ht; exact h5 x ho
    · split
      · rename_i heq; cases heq; exact absurd rfl ht
      all_goals trivial

/-- Each header a chain `ipv6::headers_valid` takes meets `ExtRule`. -/
theorem hdrs_entries (cfg : Ipv6Config) (field payload : Nat) (body : Bytes) :
    ∀ (hs : List (ip.Extension × Bytes)) (pos : Nat) (first : Bool) (s0 s : ipv6.Seen),
      hdrsSeen cfg field payload body pos first s0 hs = some s →
      (first = true → s0.alert = false ∧ s0.jumbo = false) →
      ∀ e ∈ entries cfg field pos hs, ExtRule e := by
  intro hs
  induction hs with
  | nil => intro _ _ _ _ _ _ e he; simp [entries] at he
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    intro pos first s0 s hseen h0 e he
    simp only [hdrsSeen] at hseen
    cases hh : hdrSeen cfg field payload pos first rest.isEmpty h d body s0 with
    | none => rw [hh] at hseen; cases hseen
    | some s' =>
      rw [hh] at hseen
      simp only at hseen
      simp only [entries, List.mem_cons] at he
      rcases he with rfl | he
      · cases h with
        | HopByHop nh' sp =>
          simp only [hdrSeen] at hh
          split at hh
          · rename_i hc
            obtain ⟨hfirst, -, -, hos⟩ := hc
            obtain ⟨ha, hj⟩ := h0 hfirst
            exact optsSendable_counts _ _ _ hos ha hj
          · cases hh
        | DestinationOptions nh' sp =>
          simp only [hdrSeen] at hh
          split at hh
          · rename_i hc
            exact dest_rule _ _ cfg _ _ _ d hc.2.2
          · cases hh
        | Routing _ _ _ _ => simp [ExtRule, entryOf]
        | Fragment _ _ _ _ => simp [ExtRule, entryOf]
        | Authentication _ _ _ _ => simp [ExtRule, entryOf]
      · exact ih _ false s' s hseen (fun h => by cases h) e he

/-! ## The packet's length -/

theorem byteAt_b (b : Bytes) (k : Nat) : byteAt b (40 + k) = byteAt (b.drop 40) k :=
  (Ipv6Write.byteAt_drop b 40 k).symm

/-- A packet whose first header is Hop-by-Hop Options with data `d`: its
Jumbo Payload field is the one of `d`. -/
theorem jumbo_field_hbh (b : Bytes) (nh' : U8) (sp : fictionet_codec.parse.Span) (d r : Bytes)
    (hdrop : b.drop 40 = headerOctets (.HopByHop nh' sp) d ++ r) (hsh : Shaped (.HopByHop nh' sp) d)
    (hnh : v6NextHeader b = 0) (h40 : 40 ≤ b.length) :
    v6JumboField b = findJumboPayload 42 d := by
  obtain ⟨h8, hmax⟩ := hsh
  have hn := nh'.hBounds
  obtain ⟨l0, l1, lc, ld, lfit⟩ := options_layout nh'.val d r (by scalar_tac) h8 hmax
  simp only [headerOctets] at hdrop
  rw [← hdrop] at l1 lc lfit
  have hb41 : byteAt b 41 = byteAt (b.drop 40) 1 := byteAt_b b 1
  have hlen : (b.drop 40).length = b.length - 40 := by simp
  unfold v6JumboField
  rw [if_t ⟨hnh, by rw [hb41]; omega⟩]
  congr 1
  rw [hb41]
  have : slice b 42 (6 + 8 * byteAt (b.drop 40) 1) = slice (b.drop 40) 2 (8 + 8 * byteAt (b.drop 40) 1 - 2) := by
    simp only [slice, List.drop_drop]
    congr 1; omega
  rw [this, lc]

/-! ## Every sendable packet is an encoding -/

theorem chainOctets_pos (hs : List (ip.Extension × Bytes)) (hshape : ∀ x ∈ hs, Shaped x.1 x.2)
    (hne : hs ≠ []) : 8 ≤ (chainOctets hs).length := by
  match hs, hne with
  | (h, d) :: rest, _ =>
    have hsh := hshape (h, d) (by simp)
    simp only [chainOctets, List.length_append]
    cases h with
    | HopByHop _ _ => simp only [Shaped] at hsh; simp [headerOctets]; omega
    | DestinationOptions _ _ => simp only [Shaped] at hsh; simp [headerOctets]; omega
    | Routing _ _ _ _ => simp only [Shaped] at hsh; simp [headerOctets]; omega
    | Fragment _ _ _ _ => simp [headerOctets, FictionetSpec.Ip.Host.Witness.natBytes_length]
    | Authentication _ _ _ _ => simp [Shaped] at hsh

theorem tailAt_offset (nh pos : Nat) (fd : Bool) : (tailAt nh pos fd).offset = pos := by
  unfold tailAt
  split
  · rfl
  split
  · rfl
  split <;> rfl

/-- The Hop-by-Hop Options area of a packet whose chain starts with Hop-by-Hop
Options with data `d`. -/
theorem hbh_area (b : Bytes) (nh' : U8) (sp : fictionet_codec.parse.Span) (d r : Bytes)
    (hdrop : b.drop 40 = headerOctets (.HopByHop nh' sp) d ++ r) (hsh : Shaped (.HopByHop nh' sp) d)
    (h40 : 40 ≤ b.length) :
    48 + 8 * byteAt b 41 ≤ b.length ∧ slice b 42 (6 + 8 * byteAt b 41) = d ∧
      8 + 8 * byteAt b 41 = 2 + d.length := by
  obtain ⟨h8, hmax⟩ := hsh
  have hn := nh'.hBounds
  obtain ⟨l0, l1, lc, ld, lfit⟩ := options_layout nh'.val d r (by scalar_tac) h8 hmax
  simp only [headerOctets] at hdrop
  rw [← hdrop] at l1 lc lfit
  have hb41 : byteAt b 41 = byteAt (b.drop 40) 1 := byteAt_b b 1
  have hlen : (b.drop 40).length = b.length - 40 := by simp
  refine ⟨by rw [hb41]; omega, ?_, by rw [hb41]; exact l1⟩
  rw [hb41]
  have : slice b 42 (6 + 8 * byteAt (b.drop 40) 1) =
      slice (b.drop 40) 2 (8 + 8 * byteAt (b.drop 40) 1 - 2) := by
    simp only [slice, List.drop_drop]
    congr 1; omega
  rw [this, lc]

/-- **Every packet `ipv6::valid` takes is an encoding.** -/
theorem encodes_of_sendable (cfg : Ipv6Config) (b : Bytes) (payload nh : Nat)
    (hs : List (ip.Extension × Bytes)) (body : Bytes)
    (hpay : payload = (chainOctets hs).length + body.length)
    (hlen : b.length = 40 + payload)
    (hdrop : b.drop 40 = chainOctets hs ++ body)
    (hver : v6Version b = 6) (hfield : v6PayloadLength b = if 65535 < payload then 0 else payload)
    (hnh : v6NextHeader b = nh)
    (hlink : Linked nh hs) (hshape : ∀ x ∈ hs, Shaped x.1 x.2)
    (hsend : Sendable cfg (if 65535 < payload then 0 else payload) payload nh hs body) :
    ∃ q, ipv6Meaning cfg.withIpsec b = some q ∧
      q.exts = entries cfg (if 65535 < payload then 0 else payload) 40 hs ∧ q.body = body ∧
      Ipv6Encodes cfg q b := by
  generalize hfdef : (if 65535 < payload then 0 else payload) = field at hfield hsend ⊢
  obtain ⟨s, hseen, htail, hjumbo⟩ := hsend
  obtain ⟨hok, hsoft⟩ := chainOk_of_seen cfg field payload body hs 40 nh true seen0 s hlink hshape
    hseen rfl htail
  have hwalk := walk_chain cfg payload field body
    (tailAt (after nh hs) (40 + (chainOctets hs).length) s.fragment_data) hs 40 nh 6 true hok
  obtain ⟨⟨fj, fr, ff⟩, fd⟩ := hdrs_flags cfg field payload body hs 40 true seen0 s hseen
  have h40 : 40 ≤ b.length := by omega
  -- an empty chain ends at once, and is no Hop-by-Hop header
  have hempty : hs = [] → nh ≠ 0 := by
    intro he
    subst he
    simp only [hdrsSeen, Option.some.injEq] at hseen
    subst hseen
    exact (htail rfl).1
  -- the first header when the packet names Hop-by-Hop Options
  have hfirst : nh = 0 → ∃ nh' sp d rest, hs = (.HopByHop nh' sp, d) :: rest := by
    intro h0
    cases hs with
    | nil => exact absurd h0 (hempty rfl)
    | cons x rest =>
      obtain ⟨h, d⟩ := x
      have hk := hlink.1
      cases h with
      | HopByHop nh' sp => exact ⟨nh', sp, d, rest, rfl⟩
      | _ => simp [kindOf] at hk; omega
  -- the packet's length
  have hpl : v6PacketPayloadLength b = payload := by
    unfold v6PacketPayloadLength
    rw [hfield, ← hfdef]
    by_cases hbig : 65535 < payload
    · rw [if_t hbig, if_t rfl]
      obtain ⟨hj, -, -⟩ := hjumbo hbig
      rcases fj hj with h0 | ⟨nh', sp, d, rest, hhs, -, L, hL, hLv⟩
      · simp [seen0] at h0
      · subst hhs
        have hk : nh = 0 := by have := hlink.1; simp [kindOf] at this; omega
        obtain ⟨-, -, ⟨-, hstop⟩, -⟩ := hok
        have hjf := jumbo_field_hbh b nh' sp d (chainOctets rest ++ body)
          (by rw [hdrop]; simp [chainOctets, List.append_assoc]) (hshape (.HopByHop nh' sp, d) (by simp))
          (by rw [hnh, hk]) h40
        have hfind := find_jumbo_walk cfg 40 field 42 d hstop
        rw [hL] at hfind
        obtain ⟨x, hfx⟩ : ∃ x, findJumboPayload 42 d = some x := by
          cases hfj : findJumboPayload 42 d with
          | none => rw [hfj] at hfind; simp at hfind
          | some x => exact ⟨x, rfl⟩
        rw [hfx] at hfind
        simp only [Option.map_some, Option.some.injEq] at hfind
        have hx2 : x.2 = payload := by rw [hfind, hLv]
        have hv : v6ValidJumboField b = some x := by
          unfold v6ValidJumboField; rw [hjf, hfx]; simp [hx2, hbig]
        rw [hv]; simp [hx2]
    · rw [if_f hbig]
      by_cases hz : payload = 0
      · rw [if_t hz]
        have hnone : v6JumboField b = none := by
          unfold v6JumboField
          rw [if_f (by omega)]
        unfold v6ValidJumboField
        rw [hnone]; simp [hz]
      · rw [if_f hz]
  have hpayload : v6Payload b = chainOctets hs ++ body := by
    unfold v6Payload slice
    rw [hpl, hdrop]
    exact List.take_of_length_le (by simp; omega)
  -- the walk over the packet
  have hw : ipv6Walk cfg.withIpsec b =
      { exts := entries cfg field 40 hs
        soft := softs cfg field body 40 hs
        result := .ok (tailAt (after nh hs) (40 + (chainOctets hs).length) s.fragment_data) } := by
    unfold ipv6Walk
    rw [if_f ?_, hpl, hnh, hpayload, hfield, ← hfdef]
    · rw [hfdef]; exact hwalk
    · rintro ⟨h1, h2, h3⟩
      have hpl0 : v6PacketPayloadLength b = 0 := by
        unfold v6PacketPayloadLength
        rw [if_t h1, h3]; rfl
      rw [hpl] at hpl0
      have hne : hs ≠ [] := by
        intro he; exact hempty he (by rw [← hnh]; exact h2)
      have := chainOctets_pos hs hshape hne
      omega
  -- no early Hop-by-Hop error
  have hearly : v6EarlyHbhError cfg.withIpsec b = none := by
    rw [v6EarlyHbhError_withIpsec]
    unfold v6EarlyHbhError
    split
    · rename_i hc
      obtain ⟨hz, h0, -⟩ := hc
      obtain ⟨nh', sp, d, rest, hhs⟩ := hfirst (by rw [← hnh]; exact h0)
      subst hhs
      obtain ⟨-, -, ⟨-, hstop⟩, -⟩ := hok
      obtain ⟨-, hsl, -⟩ := hbh_area b nh' sp d (chainOctets rest ++ body)
        (by rw [hdrop]; simp [chainOctets, List.append_assoc]) (hshape (.HopByHop nh' sp, d) (by simp)) h40
      rw [hsl]
      have : field = 0 := by rw [← hfield]; exact hz
      rw [← this]
      exact hstop
    · rfl
  have hoff := tailAt_offset (after nh hs) (40 + (chainOctets hs).length) s.fragment_data
  -- the meaning
  have hmean : ipv6Meaning cfg.withIpsec b = some
      { header :=
          { trafficClass := BitVec.ofNat 8 (v6TrafficClass b)
            flowLabel := BitVec.ofNat 20 (v6FlowLabel b)
            payloadLength := BitVec.ofNat 16 (v6PayloadLength b)
            nextHeader := BitVec.ofNat 8 (v6NextHeader b)
            hopLimit := BitVec.ofNat 8 (v6HopLimit b)
            src := BitVec.ofNat 128 (v6Src b)
            dst := BitVec.ofNat 128 (v6Dst b) }
        exts := entries cfg field 40 hs
        tail := tailAt (after nh hs) (40 + (chainOctets hs).length) s.fragment_data
        body := body } := by
    unfold ipv6Meaning
    rw [if_t ⟨h40, by omega, hver⟩, hw]
    simp only [Option.some.injEq]
    congr 1
    rw [hoff, hpl]
    simp only [slice]
    have hd2 : b.drop (40 + (chainOctets hs).length) = body := by
      rw [← List.drop_drop, hdrop]; simp
    rw [hd2]
    exact List.take_of_length_le (by omega)
  refine ⟨_, hmean, rfl, rfl, ?_⟩
  -- the first header's options when it is Hop-by-Hop Options
  have hopts : ∀ nh' sp d rest, hs = (.HopByHop nh' sp, d) :: rest →
      OptsSendable payload seen0 (walkOptions cfg true 40 field 42 d).options := by
    intro nh' sp d rest hhs
    subst hhs
    simp only [hdrsSeen] at hseen
    cases hh : hdrSeen cfg field payload 40 true rest.isEmpty (.HopByHop nh' sp) d body seen0 with
    | none => rw [hh] at hseen; cases hseen
    | some s' =>
      simp only [hdrSeen] at hh
      split at hh
      · rename_i hc; exact hc.2.2.2
      · cases hh
  have hfd0 : s.fragment_data = true → s.fragment = true := fd (fun h => by simp [seen0] at h)
  refine ⟨?_, by rw [hpl]; exact hlen, hmean, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- valid: no error at all
    intro e he
    unfold Ipv6HasError at he
    split at he
    · rcases he with h | ⟨-, -, h⟩ <;> omega
    · exact he.2 hver
    · obtain ⟨-, -, h⟩ := he
      rw [hearly, hw] at h
      simp [hsoft] at h
  · -- a jumbogram has no Fragment header
    intro hj
    have h0 : nh = 0 := by
      unfold v6JumboField at hj
      split at hj
      · rename_i hc; rw [← hnh]; exact hc.1
      · exact absurd rfl hj
    obtain ⟨nh', sp, d, rest, hhs⟩ := hfirst h0
    have hos := hopts nh' sp d rest hhs
    have hstop : (walkOptions cfg true 40 field 42 d).stop = none := by
      have hok' := hok
      rw [hhs] at hok'
      exact hok'.2.2.1.2
    have hjf := jumbo_field_hbh b nh' sp d (chainOctets rest ++ body)
      (by rw [hdrop, hhs]; simp [chainOctets, List.append_assoc]) (hshape (.HopByHop nh' sp, d) (by rw [hhs]; simp))
      (by rw [hnh, h0]) h40
    rw [hjf] at hj
    have hfind := find_jumbo_walk cfg 40 field 42 d hstop
    obtain ⟨L, hL⟩ : ∃ L, firstJumbo (walkOptions cfg true 40 field 42 d).options = some L := by
      cases hc : firstJumbo (walkOptions cfg true 40 field 42 d).options with
      | some L => exact ⟨L, rfl⟩
      | none =>
        rw [hc] at hfind
        cases hf : findJumboPayload 42 d with
        | none => exact absurd hf hj
        | some x => rw [hf] at hfind; simp at hfind
    have hbig := (firstJumbo_walk cfg 40 field 42 d hstop L hL).1
    have hLv := optsSendable_jumbo _ _ _ hos L hL
    obtain ⟨-, hnf, hnah⟩ := hjumbo (by omega)
    have hnk := (ff hnf).2
    have hfd : s.fragment_data = false := by
      cases h : s.fragment_data
      · rfl
      · rw [hfd0 h] at hnf; cases hnf
    obtain ⟨n0, n43, n44, n60, -⟩ := htail hfd
    rw [hnh, hpayload, chainHasFragment_chain body hs nh hlink hshape hnk]
    by_cases h51 : after nh hs = 51
    · have : ¬ chainHasFragment 51 body = true := fun hc => hnah ⟨h51, hc⟩
      rw [h51]; simpa using this
    · rw [chainHasFragment.eq_def]
      simp [nhFragment, nhHopByHop, nhRouting, nhDestination, nhAuth, n0, n43, n44, n60, h51]
  · -- RSVP carries a Router Alert for RSVP
    intro off hto
    simp only at hto
    unfold tailAt at hto
    split at hto
    · cases hto
    rename_i hfd
    split at hto
    · cases hto
    rename_i h59
    split at hto
    · cases hto
    rename_i h5150
    simp only [Ipv6Tail.upper.injEq] at hto
    obtain ⟨h46, -⟩ := hto
    have hfd' : s.fragment_data = false := by simpa using hfd
    obtain ⟨-, -, -, -, alt⟩ := htail hfd'
    have hrsvp : s.rsvp = true := by
      rcases alt with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, -, -, hr⟩
      · omega
      · omega
      · omega
      · exact hr h46
    rcases fr hrsvp with h0 | ⟨nh', sp, d, rest, hhs, -, hRA⟩
    · simp [seen0] at h0
    · refine ⟨entryOf cfg field 40 (.HopByHop nh' sp) d, ?_, _, rfl, fun _ => hRA⟩
      simp only
      rw [hhs]; simp [entries]
  · -- each header's options
    intro e he
    exact hdrs_entries cfg field payload body hs 40 true seen0 s hseen (fun _ => ⟨rfl, rfl⟩) e he
  · -- an Authentication Header as a sender writes it
    intro off hto
    simp only at hto
    unfold tailAt at hto
    split at hto
    · cases hto
    rename_i hfd
    split at hto
    · cases hto
    split at hto
    · simp only [Ipv6Tail.ipsec.injEq] at hto
      obtain ⟨h51, -⟩ := hto
      have hfd' : s.fragment_data = false := by simpa using hfd
      obtain ⟨-, -, -, -, alt⟩ := htail hfd'
      rw [nhAuth_val] at h51
      rcases alt with e | ⟨-, a, ha⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
      · omega
      · exact ⟨a, ha⟩
      · omega
      · omega
    · cases hto
  · -- ESP as a sender writes it
    intro off hto
    simp only at hto
    unfold tailAt at hto
    split at hto
    · cases hto
    rename_i hfd
    split at hto
    · cases hto
    split at hto
    · simp only [Ipv6Tail.ipsec.injEq] at hto
      obtain ⟨h50, -⟩ := hto
      have hfd' : s.fragment_data = false := by simpa using hfd
      obtain ⟨-, -, -, -, alt⟩ := htail hfd'
      rcases alt with e | ⟨e, -⟩ | ⟨-, x, hx⟩ | ⟨-, -, e, -⟩
      · omega
      · omega
      · exact ⟨x, hx⟩
      · omega
    · cases hto
  · -- each Fragment header's reserved fields are zero
    intro e he o m i hext
    obtain ⟨hpos, h1, h2⟩ := entries_fragment_bytes cfg field body hs 40 hshape e he o m i hext
    rw [← hdrop] at h1 h2
    rw [show e.pos + 1 = 40 + (e.pos - 40 + 1) by omega, byteAt_b,
      show e.pos + 2 = 40 + (e.pos - 40 + 2) by omega, ← Ipv6Write.be16_drop]
    exact ⟨h1, h2⟩

end Ipv6EncodeSound
