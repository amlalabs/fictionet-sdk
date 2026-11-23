import Ipv6EncodeFacts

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

open Ipv6EncodeDefs Ipv6EncodeWalk Ipv6EncodeSend Ipv6EncodeFacts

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

end Ipv6EncodeSound
