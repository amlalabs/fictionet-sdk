import Ipv6EncodeValidHeaders
import Ipv6EncodeValidFragment
import Ipv6EncodeSend
import Ipv6EncodeChain
import Ipv6EncodeWrite
import Ipv6EncodeWalk
import Ipv6Walk.Constants

/-! # `ipv6::valid` against `Sendable`

`ipv6::tail_valid`, what follows the header chain, the jumbogram and fragment
checks, and `ipv6::valid` itself: the sender check of `ipv6::encode`, over a
packet laid out as the encoder writes it (the fixed header, the chain of
headers, then the body). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6EncodeDefs Ipv6EncodeSend Ipv6EncodeWalk Ipv6Walk
open Ipv6EncodeValidFragment Ipv6EncodeValidHeaders

set_option autoImplicit false

namespace Ipv6EncodeValid

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## `ipv6::tail_valid` -/

theorem tail_valid_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (nh : U8) (at' : Usize) (s : ipv6.Seen)
    (body : Bytes) (hat : at'.val ≤ p.length) (hdrop : (wire p.val).drop at'.val = body) :
    ipv6.tail_valid inst p nh at' s ⦃ b => (b = true ↔ TailSendable cfg nh.val body s) ⦄ := by
  obtain ⟨-, hup, -⟩ := hrep
  have k0 : ipv6.HOP_BY_HOP.val = 0 := by rw [ProtoIp.ipv6_HOP_BY_HOP_eq]; rfl
  have k43 : ipv6.ROUTING.val = 43 := by rw [ProtoIp.ipv6_ROUTING_eq]; rfl
  have k44 : ipv6.FRAGMENT.val = 44 := by rw [ProtoIp.ipv6_FRAGMENT_eq]; rfl
  have k60 : ipv6.DESTINATION.val = 60 := by rw [ProtoIp.ipv6_DESTINATION_eq]; rfl
  have k59 : ipv6.NO_NEXT.val = 59 := by rw [ProtoIp.ipv6_NO_NEXT_eq]; rfl
  have k51 : ipv6.AH.val = 51 := by rw [ProtoIp.ipv6_AH_eq]; rfl
  have k50 : ipv6.ESP.val = 50 := by rw [ProtoIp.ipv6_ESP_eq]; rfl
  have k58 : ipv6.ICMPV6.val = 58 := by
    have e : ipv6.ICMPV6 = 58#u8 := ProtoIp.ipv6_ICMPV6_eq
    rw [e]; rfl
  have k46 : ipv6.RSVP.val = 46 := by
    have e : ipv6.RSVP = 46#u8 := ProtoIp.ipv6_RSVP_eq
    rw [e]; rfl
  unfold ipv6.tail_valid
  split
  · rename_i h1
    have h1' : nh.val = 0 ∨ nh.val = 43 ∨ nh.val = 44 ∨ nh.val = 60 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, ueq_iff, k0, k43, k44, k60] at h1
      omega
    simp only [WP.spec_ok]
    constructor
    · intro h
      cases h
    · intro hT
      unfold TailSendable at hT
      obtain ⟨n0, n43, n44, n60, -⟩ := hT
      omega
  · rename_i h1
    have h1' : ¬ (nh.val = 0 ∨ nh.val = 43 ∨ nh.val = 44 ∨ nh.val = 60) := by
      intro h
      apply h1
      simp only [Bool.or_eq_true, decide_eq_true_eq, ueq_iff, k0, k43, k44, k60]
      omega
    split
    · rename_i h2
      have h2' : nh.val = 59 := by
        rw [ueq_iff, k59] at h2
        exact h2
      simp only [WP.spec_ok]
      constructor
      · intro _
        unfold TailSendable
        exact ⟨by omega, by omega, by omega, by omega, Or.inl h2'⟩
      · intro _
        trivial
    · rename_i h2
      have h2' : ¬ nh.val = 59 := by
        intro h
        apply h2
        rw [ueq_iff, k59]
        exact h
      split
      · rename_i h3
        have h3' : nh.val = 51 := by
          rw [ueq_iff, k51] at h3
          exact h3
        apply WP.spec_mono (Ipv6EncodeChain.ah_valid_spec p at' hat)
        intro b hb
        rw [hdrop] at hb
        rw [hb]
        constructor
        · rintro ⟨a, ha⟩
          unfold TailSendable
          exact ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inl ⟨h3', a, ha⟩)⟩
        · intro hT
          unfold TailSendable at hT
          obtain ⟨-, -, -, -, hd⟩ := hT
          rcases hd with h | ⟨-, a, ha⟩ | ⟨h, -⟩ | ⟨-, h, -, -, -⟩
          · omega
          · exact ⟨a, ha⟩
          · omega
          · omega
      · rename_i h3
        have h3' : ¬ nh.val = 51 := by
          intro h
          apply h3
          rw [ueq_iff, k51]
          exact h
        split
        · rename_i h4
          have h4' : nh.val = 50 := by
            rw [ueq_iff, k50] at h4
            exact h4
          apply WP.spec_mono (Ipv6EncodeChain.esp_valid_spec p at' hat)
          intro b hb
          rw [hdrop] at hb
          rw [hb]
          constructor
          · rintro ⟨e, he⟩
            unfold TailSendable
            exact ⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr (Or.inl ⟨h4', e, he⟩))⟩
          · intro hT
            unfold TailSendable at hT
            obtain ⟨-, -, -, -, hd⟩ := hT
            rcases hd with h | ⟨h, -, -⟩ | ⟨-, e, he⟩ | ⟨-, -, h, -, -⟩
            · omega
            · omega
            · exact ⟨e, he⟩
            · omega
        · rename_i h4
          have h4' : ¬ nh.val = 50 := by
            intro h
            apply h4
            rw [ueq_iff, k50]
            exact h
          simp only [hup nh, bind_ok]
          split
          · rename_i hc
            have hc' : nh.val = 58 ∨ cfg.recognizesUpper nh.val = true := by
              simpa [ueq_iff, k58] using hc
            simp only [WP.spec_ok]
            constructor
            · intro hv
              unfold TailSendable
              refine ⟨by omega, by omega, by omega, by omega,
                Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, hc', fun hR => ?_⟩))⟩
              have hnr : nh = ipv6.RSVP := (ueq_iff _ _).mpr (by rw [hR, k46])
              rw [hnr] at hv
              simpa using hv
            · intro hT
              unfold TailSendable at hT
              obtain ⟨-, -, -, -, hd⟩ := hT
              rcases hd with h | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨-, -, -, -, hrs⟩
              · omega
              · omega
              · omega
              · by_cases hR : nh.val = 46
                · simp [hrs hR]
                · have hne : nh ≠ ipv6.RSVP := fun h => hR (by
                    have := (ueq_iff _ _).mp h
                    rw [k46] at this
                    exact this)
                  simp [hne]
          · rename_i hc
            have hnc : ¬ (nh.val = 58 ∨ cfg.recognizesUpper nh.val = true) := by
              intro h
              apply hc
              simpa [ueq_iff, k58] using h
            simp only [WP.spec_ok]
            constructor
            · intro h
              cases h
            · intro hT
              unfold TailSendable at hT
              obtain ⟨-, -, -, -, hd⟩ := hT
              rcases hd with h | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨-, -, -, hc2, -⟩
              · omega
              · omega
              · omega
              · exact absurd hc2 hnc

/-! ## The chain's Next Header, and the jumbogram and fragment checks -/

theorem after_pairs (hs : List (ip.Extension × Bytes)) :
    ∀ (n : Nat) (headers : List ip.Extension) (b : Bytes),
      hs.map Prod.fst = headers →
        Ipv6EncodeDefs.after n (Ipv6EncodeDefs.pairs headers b) = Ipv6EncodeDefs.after n hs := by
  induction hs with
  | nil =>
    intro n headers b h
    subst h
    rfl
  | cons x rest ih =>
    intro n headers b h
    subst h
    exact ih (Ipv6EncodeDefs.namesOf x.1) (rest.map Prod.fst) b rfl

/-- The Payload Length checks `ipv6::valid` makes after the chain, on the walk's
`seen` and the Next Header `last` after the chain. -/
theorem ptail_spec (s2 : Slice U8) (sizes : ipv6.Sizes) (seen : ipv6.Seen) (last : U8)
    (aft : Usize) (body : Bytes) (hle : aft.val ≤ s2.length)
    (hseg : seg (wire s2.val) aft.val s2.length = body) :
    (do
      if sizes.payload > ipv6.PAYLOAD_MAX then
        if seen.jumbo then
          if seen.fragment then ok false
          else
            let i := Slice.len s2
            let b ← ipv6.fragment_follows s2 ipv6.AH aft i
            if (last = ipv6.AH) && b then ok false else ok true
        else ok false
      else ok true : Result Bool) ⦃ v =>
      (v = true ↔ (65535 < sizes.payload.val → seen.jumbo = true ∧ seen.fragment = false ∧
        ¬ (last.val = 51 ∧ chainHasFragment 51 body = true))) ⦄ := by
  have hmax := usize_max s2
  have k51 : ipv6.AH.val = 51 := by rw [ProtoIp.ipv6_AH_eq]; rfl
  have hslen : (Slice.len s2).val = s2.length := Slice.len_val s2
  rw [ProtoIp.ipv6_PAYLOAD_MAX_eq]
  split
  · rename_i hP
    have hP' : 65535 < sizes.payload.val := by scalar_tac
    split
    · rename_i hJ
      split
      · rename_i hF
        simp only [WP.spec_ok]
        constructor
        · intro h
          cases h
        · intro h
          have h2 := (h hP').2.1
          rw [hF] at h2
          cases h2
      · rename_i hF
        step with Ipv6EncodeChain.fragment_follows_spec s2 ipv6.AH aft (Slice.len s2)
          (by rw [hslen]; exact hle) (le_of_eq hslen) as ⟨b, hb⟩
        rw [k51, hslen, hseg] at hb
        split
        · rename_i hLA
          have hLA' : last.val = 51 ∧ b = true := by
            simpa [ueq_iff, k51] using hLA
          simp only [WP.spec_ok]
          constructor
          · intro h
            cases h
          · intro h
            exact absurd ⟨hLA'.1, hb.symm.trans hLA'.2⟩ ((h hP').2.2)
        · rename_i hLA
          simp only [WP.spec_ok]
          refine ⟨fun _ => ?_, fun _ => by trivial⟩
          intro _
          have hF' : seen.fragment = false := by simpa using hF
          refine ⟨hJ, hF', fun ⟨h51, hc⟩ => hLA ?_⟩
          simp [ueq_iff, k51, h51, hb.trans hc]
    · rename_i hJ
      simp only [WP.spec_ok]
      constructor
      · intro h
        cases h
      · intro h
        exact absurd (h hP').1 hJ
  · rename_i hP
    simp only [WP.spec_ok]
    refine ⟨fun _ => ?_, fun _ => by trivial⟩
    intro h
    exact absurd h hP

/-! ## `ipv6::valid` -/

/-- `ipv6::valid`: the packet written from the fixed header, the chain of
extension headers `headers` (each with its data in `hs`), then `body` may be
sent to the node `cfg` exactly when `Sendable` says so. -/
theorem valid_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (s2 : Slice U8) (nh : U8) (headers : Slice ip.Extension)
    (hs : List (ip.Extension × Bytes)) (F body : Bytes) (c : Usize) (sz : ipv6.Sizes)
    (hhs : hs.map Prod.fst = headers.val)
    (hlay : (wire s2.val) = F ++ chainOctets hs ++ body) (hF : F.length = 40)
    (hc : c.val = (chainOctets hs).length)
    (hpay : sz.payload.val = (chainOctets hs).length + body.length)
    (hshape : ∀ x ∈ hs, Shaped x.1 x.2) :
    ipv6.valid inst s2 nh headers c sz ⦃ v =>
      (v = true ↔ Sendable cfg sz.field.val sz.payload.val nh.val hs body) ⦄ := by
  have hmax := usize_max s2
  have hH : ipv6.HEADER.val = 40 := by rw [ProtoIp.ipv6_HEADER_eq]; rfl
  have hplen : s2.length = 40 + sz.payload.val := by
    have h1 := congrArg List.length hlay
    rw [wire_len] at h1
    simp only [List.length_append] at h1
    omega
  have hdrop : (wire s2.val).drop (F.length + (chainOctets hs).length) = body := by
    rw [hlay]
    exact drop_mid F _ body
  have hhv := headers_valid_spec inst cfg hrep s2 headers sz hs F body hF hhs hplen hlay hshape
  unfold ipv6.valid
  apply WP.spec_bind hhv
  intro o ho
  cases o with
  | none =>
    dsimp only
    simp only [WP.spec_ok]
    unfold Sendable
    rw [← ho]
    simp
  | some seen =>
    dsimp only
    have hsum : ipv6.HEADER.val + c.val ≤ Usize.max := by scalar_tac
    step as ⟨aft, ha⟩
    step with Ipv6EncodeWrite.after_chain_spec nh headers body as ⟨last, hl⟩
    have hlast : last.val = Ipv6EncodeDefs.after nh.val hs := by
      rw [hl]
      exact after_pairs hs _ _ body hhs
    have haft : aft.val = F.length + (chainOctets hs).length := by omega
    have hle : aft.val ≤ s2.length := by omega
    have hdropA : (wire s2.val).drop aft.val = body := by
      rw [haft]
      exact hdrop
    have hseg : seg (wire s2.val) aft.val s2.length = body := by
      rw [← wire_len]
      unfold seg
      rw [List.take_length]
      exact hdropA
    have hSend : Sendable cfg sz.field.val sz.payload.val nh.val hs body ↔
        ((seen.fragment_data = false → TailSendable cfg (Ipv6EncodeDefs.after nh.val hs) body seen) ∧
          (65535 < sz.payload.val → seen.jumbo = true ∧ seen.fragment = false ∧
            ¬ (Ipv6EncodeDefs.after nh.val hs = 51 ∧ chainHasFragment 51 body = true))) := by
      unfold Sendable
      rw [← ho]
      constructor
      · rintro ⟨t, ht, h1, h2⟩
        cases ht
        exact ⟨h1, h2⟩
      · intro h
        exact ⟨seen, rfl, h.1, h.2⟩
    split
    · rename_i hfd
      rw [hSend]
      apply WP.spec_mono (ptail_spec s2 sz seen last aft body hle hseg)
      intro v hv
      rw [hlast] at hv
      constructor
      · intro h
        exact ⟨fun h' => absurd (hfd.symm.trans h') (by decide), hv.mp h⟩
      · rintro ⟨-, hP⟩
        exact hv.mpr hP
    · rename_i hfd
      have hfd' : seen.fragment_data = false := by simpa using hfd
      step with tail_valid_spec inst cfg hrep s2 last aft seen body hle hdropA as ⟨b, hb⟩
      rw [hlast] at hb
      split
      · rename_i hbt
        rw [hSend]
        apply WP.spec_mono (ptail_spec s2 sz seen last aft body hle hseg)
        intro v hv
        rw [hlast] at hv
        constructor
        · intro h
          exact ⟨fun _ => hb.mp hbt, hv.mp h⟩
        · rintro ⟨-, hP⟩
          exact hv.mpr hP
      · rename_i hbf
        simp only [WP.spec_ok]
        rw [hSend]
        constructor
        · intro h
          cases h
        · rintro ⟨h1, -⟩
          exact absurd (hb.mpr (h1 hfd')) hbf

end Ipv6EncodeValid
