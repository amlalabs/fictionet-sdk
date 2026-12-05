import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.V4.Base.Quoted
import IpLayer.Lemmas.V4.Deliver.HandleRedirect
import IpLayer.Lemmas.V4.Echo.V4Echo
import IpLayer.Lemmas.V4.Deliver.V4DeliverPost
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Lemmas.SpecFields.Recv4
import IpLayer.Lemmas.SpecFields.Pmtu4

/-! # The answer to an ICMPv4 error message (`Answer4` for kinds 3, 11 and 12)

This file: `answer4_of_error_kind`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- Helper for `Answer4` on an accepted ICMPv4 message with `kind ∈ {3, 11, 12}`
(unconditional, handling `Icmp4HasError .shortQuote`, `quotedProtocol = none`,
and `quotedProtocol = some pr` including `pr = 1`). -/
theorem answer4_of_error_kind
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
      cases hqp : deliveredQuotedProtocol4 q0 with
      | none =>
        rcases htk with h3 | h11 | h12
        · have hmn : icmp4Meaning d_m.payload = some (.destinationUnreachable
              (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (if icmpCode (payload4 w) = 4 then some (BitVec.ofNat 16 (be16 (payload4 w) 6)) else none) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h3, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            Answer4ResponseFields.spec (now := t) {
                x := _, dest_spec := spec_c, meaning := hmn,
                spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                received_clock := 0, transmitted_clock := 0,
                allowed := ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩,
                outcome := ⟨rfl, rfl⟩ },
            fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
        · have hmn : icmp4Meaning d_m.payload = some (.timeExceeded
              (BitVec.ofNat 8 (icmpCode (payload4 w))) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h11, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            Answer4ResponseFields.spec (now := t) {
                x := _, dest_spec := spec_c, meaning := hmn,
                spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                received_clock := 0, transmitted_clock := 0,
                allowed := ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩,
                outcome := ⟨rfl, rfl⟩ },
            fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
        · have hmn : icmp4Meaning d_m.payload = some (.parameterProblem
              (BitVec.ofNat 8 (icmpCode (payload4 w))) (BitVec.ofNat 8 (byteAt (payload4 w) 4)) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h12, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
            Answer4ResponseFields.spec (now := t) {
                x := _, dest_spec := spec_c, meaning := hmn,
                spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                received_clock := 0, transmitted_clock := 0,
                allowed := ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩,
                outcome := ⟨rfl, rfl⟩ },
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
              Answer4ResponseFields.spec (now := t) {
                  x := _, dest_spec := spec_c, meaning := hmn,
                  spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                  received_clock := 0, transmitted_clock := 0,
                  allowed := ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩,
                  outcome := ⟨rfl, ?_⟩ },
              fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
          split_ifs <;> simp [TooBigReceived4, hostOf, RfcFormIpReading.ipHostOf]
        · have hmn : icmp4Meaning d_m.payload = some (.timeExceeded
              (BitVec.ofNat 8 (icmpCode (payload4 w))) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h11, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.toTransport pr (.timeExceeded (BitVec.ofNat 8 (icmpCode (payload4 w))) q0),
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (now := t) {
                  x := _, dest_spec := spec_c, meaning := hmn,
                  spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                  received_clock := 0, transmitted_clock := 0,
                  allowed := ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩,
                  outcome := ⟨rfl, rfl⟩ },
              fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
        · have hmn : icmp4Meaning d_m.payload = some (.parameterProblem
              (BitVec.ofNat 8 (icmpCode (payload4 w))) (BitVec.ofNat 8 (byteAt (payload4 w) 4)) q0) := by
            rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType
            simp [q0, h12, show ¬ (payload4 w).length < 8 by omega]
          refine ⟨.toTransport pr (.parameterProblem (BitVec.ofNat 8 (icmpCode (payload4 w)))
              (BitVec.ofNat 8 (byteAt (payload4 w) 4)) q0),
            ⟨fun _ => ⟨d_m, hdm, fun _ =>
              Answer4ResponseFields.spec (now := t) {
                  x := _, dest_spec := spec_c, meaning := hmn,
                  spec_dest := hspec_c, frag_reply := false, received_at := none, transmitted_at := none,
                  received_clock := 0, transmitted_clock := 0,
                  allowed := ⟨hown_c, hdst_c, hmn, by simp [hqp]⟩,
                  outcome := ⟨rfl, rfl⟩ },
              fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
  · exact ⟨.discard, ⟨fun h => absurd h hia, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩

end IpLayerV4
