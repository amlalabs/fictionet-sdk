import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.AckCheckUna
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Rfc
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common

/-! # The peer SYNs of a log before this end's first SYN

A log with no SYN of ours (`ourSyns = []`) and no FIN of ours holds no processed `<SYN,ACK>`: in
LISTEN (`start`) an ACK-bearing segment is reset or dropped, and in SYN-RECEIVED with SND.UNA =
SND.NXT the fifth check never accepts its ACK (RFC 9293 section 3.10.7.4; a passive SYN-RECEIVED
returns to LISTEN on a SYN, RFC 5961 section 4 challenges one otherwise). No crossing `<SYN,ACK>`
either (`crossingSynAck_unsent`). So the peer SYNs are the first processed initial SYN alone
(`peerSyns_unsent`). -/

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

/-- The fifth check in SYN-RECEIVED with SND.UNA = SND.NXT accepts no ACK. -/
theorem ackAction_ne_process_of_eq (m sr : Bool) (u n : UInt32) (w : Nat) (ack : UInt32)
    (hsr : sr = true) (hun : u = n) : ackAction m sr u n w ack ≠ .process := by
  subst hsr hun
  unfold ackAction
  split
  · intro h; cases h
  · rw [ite_eq_left (rfl : true = true)]
    split
    · rename_i h
      have h2 := TcpProtoSpec.SendStream.lt32_of_le32 h.2
      rw [h2] at h
      exact absurd h.1 (by decide)
    · intro h; cases h

theorem ourSyns_nil_of_append {p q : List Event} (h : ourSyns (p ++ q) = []) : ourSyns p = [] := by
  unfold ourSyns txs at h ⊢
  rw [List.filterMap_append, List.map_append, List.filter_append] at h
  exact (List.append_eq_nil_iff.mp h).1

theorem ourFinSeq_none_of_append {p q : List Event} (h : ourFinSeq (p ++ q) = none) :
    ourFinSeq p = none := by
  unfold ourFinSeq txs at h ⊢
  rw [List.filterMap_append, List.find?_append] at h
  revert h
  cases (List.filterMap Event.tx? p).find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) <;> simp

theorem ourFinSeq_none_of_phase_synReceived {a : Agreed} {tr : List Event}
    (h : phase a tr = .synReceived) : ourFinSeq tr = none := by
  cases hf : ourFinSeq tr with
  | none => rfl
  | some f =>
    exfalso
    unfold phase at h
    split at h
    · cases h
    · rename_i hc
      split at h
      · rename_i hp
        rw [hf] at hc
        simp [hp] at hc
      · split at h <;> cases h

/-- No SYN and no FIN of ours: the phase is LISTEN's or SYN-RECEIVED. -/
theorem phase_unsent {a : Agreed} {p : List Event} (hsyns : ourSyns p = [])
    (hfin : ourFinSeq p = none) : phase a p = .start ∨ phase a p = .synReceived := by
  have hsa := sndState_synAcked_false_of_ourSyns_nil a p hsyns
  have he : established a p = false := by unfold established; rw [hsa]; simp
  unfold phase
  rw [he, hfin, hsyns]
  by_cases hp : (peerSyn p).isSome = true
  · right; simp [hp]
  · left; simp [hp]

theorem syncedActionOk_synAck_unsent_ne_process {cfg : LocalConfig} {a : Agreed} {p : List Event}
    {x : Rx} {act : RxAction} (hph : phase a p = .synReceived) (hsyns : ourSyns p = [])
    (h : SyncedActionOk cfg a p x act) : act ≠ .process := by
  have hst := TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil a p hsyns
  intro hp
  subst hp
  unfold SyncedActionOk at h
  simp only at h
  split at h
  · split at h
    · split at h
      · unfold ChallengeOk at h; rcases h with h | ⟨_, _, h⟩ <;> cases h
      · cases h
    · split at h <;> cases h
  · split at h
    · unfold ChallengeOk at h; rcases h with h | ⟨_, _, h⟩ <;> cases h
    · split at h
      · split at h <;> cases h
      split at h
      · split at h <;> cases h
      · split at h
        · cases h
        · simp only [hsyns, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte] at h
          exact ackAction_ne_process_of_eq _ _ _ _ _ _ (by rw [hph]; rfl)
            (by rw [ackCheckUna_of_synReceived cfg a p hph, hst]; rfl) h.symm

theorem actionOk_synAck_unsent_ne_process {net : TcpProtoSpec.Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    {x : Rx} (hok : ActionOk net cfg a p x) (hph : phase a p = .start ∨ phase a p = .synReceived)
    (hsyns : ourSyns p = []) (hsa : x.seg.isSynAck = true) : x.d.action ≠ .process := by
  have hsyn : x.seg.header.flags.syn = true := by
    unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).1
  have hack : x.seg.header.flags.ack = true := by
    unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).2
  have hinit : x.seg.isInitialSyn = false := by
    unfold Segment.isInitialSyn; rw [hack]; simp
  intro hp
  unfold ActionOk at hok
  simp only at hok
  split at hok
  · rw [hp] at hok; cases hok
  · rcases hph with h | h
    · rw [h] at hok
      dsimp only at hok
      simp only [hp] at hok
      repeat' split at hok
      all_goals simp_all
    · rw [h] at hok
      dsimp only at hok
      simp only [hp] at hok
      rcases hok with ⟨_, hI, _⟩ | hok
      · rw [hinit] at hI; cases hI
      · repeat' split at hok
        all_goals first
          | exact syncedActionOk_synAck_unsent_ne_process h hsyns hok rfl
          | simp_all [ChallengeOk]

/-- The peer SYNs of a valid log with no SYN and no FIN of ours: the peer's first processed
initial SYN alone. -/
theorem peerSyns_unsent {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (hsyns : ourSyns p = [])
    (hfin : ourFinSeq p = none) :
    peerSyns p = (peerInitialSyn p).toList := by
  have heq : peerSyns p =
      (((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg)).toList := by
    unfold peerSyns
    dsimp only
    rw [List.findSome?_eq_none_iff.mpr ?_]
    · cases ((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)) <;> rfl
    · intro ⟨pre, e⟩ hpe
      obtain ⟨rest, shape⟩ := TcpLayerTopHandshakeSynSentAgreedEventCommon.mem_withPrefix_split hpe
      dsimp only at shape
      have hs0 : ourSyns pre = [] := ourSyns_nil_of_append (q := e :: rest) (by rw [← shape]; exact hsyns)
      have hf0 : ourFinSeq pre = none :=
        ourFinSeq_none_of_append (q := e :: rest) (by rw [← shape]; exact hfin)
      cases e with
      | received r =>
        have hrecv : RecvOk net cfg a pre r := (hEvs _ hpe).2.2.2.2.2.2
        have hnc := TcpLayerTopHandshakeSynRecvUnsentRfc.crossingSynAck_unsent pre r hs0
        show (if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pre r) then some r.seg
          else none) = none
        cases hsa : r.seg.isSynAck
        · simp
        · have hact : r.d.action ≠ .process := by
            have h8 := hrecv.2.2.2.2.2.2.2.1
            split at h8
            · rw [h8]; intro h; cases h
            · exact actionOk_synAck_unsent_ne_process h8 (phase_unsent hs0 hf0) hs0 hsa
          simp [hnc, hact]
      | _ => rfl
  rw [heq]
  rfl

end TcpLayerTopRowEmitRecords
